#!/usr/bin/env python3
"""Lightweight search and SponsorBlock API for a YouTube-embedded web player.

Video playback is served directly by YouTube's official embed player. This
server does not extract, proxy, remux, cache, or deliver video streams.
"""

from concurrent.futures import ThreadPoolExecutor, wait as wait_futures
from datetime import datetime, timezone
import hashlib
import html
import ipaddress
import json
import logging
import os
import queue
import re
import secrets
import shutil
import socket
import subprocess
import threading
import time
from urllib.parse import parse_qs, quote, quote_plus, unquote, urljoin, urlparse
import xml.etree.ElementTree as ET

import requests
from requests.adapters import HTTPAdapter
import yt_dlp
from flask import Flask, Response, jsonify, request, send_from_directory, stream_with_context
from flask_cors import CORS

HOST = os.getenv("HOST", "0.0.0.0")
PORT = int(os.getenv("PORT", "8080"))
logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("clearplay")
app = Flask(__name__)
CORS(app)

VIDEO_ID = re.compile(r"^[A-Za-z0-9_-]{11}$")
PLAYLIST_ID = re.compile(r"^[A-Za-z0-9_-]{10,100}$")
CHANNEL_ID = re.compile(r"^UC[A-Za-z0-9_-]{20,30}$")
RSS_NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "yt": "http://www.youtube.com/xml/schemas/2015",
    "media": "http://search.yahoo.com/mrss/",
}
YT_WEB_HEADERS = {
    "Accept-Language": "en-US,en;q=0.9",
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
}
YT_WEB_COOKIES = {"CONSENT": "YES+1"}
SPONSOR_CATEGORIES = [
    "sponsor", "selfpromo", "interaction", "intro", "outro", "preview",
    "music_offtopic", "filler",
]


@app.get("/")
@app.get("/index.html")
@app.get("/watch")
def index():
    return send_from_directory(os.path.join(app.root_path, "static"), "index.html")


@app.get("/manifest.webmanifest")
@app.get("/sw.js")
@app.get("/favicon.svg")
@app.get("/icon-192.png")
@app.get("/icon-512.png")
@app.get("/icon-512-maskable.png")
@app.get("/apple-touch-icon.png")
def pwa_asset():
    name = request.path.lstrip("/")
    resp = send_from_directory(os.path.join(app.root_path, "static"), name)
    if name == "sw.js":
        resp.headers["Cache-Control"] = "no-cache, no-store, must-revalidate"
    elif name == "manifest.webmanifest":
        resp.headers["Content-Type"] = "application/manifest+json; charset=utf-8"
    return resp


def _fetch_search_meta(query):
    """Best-effort extract relative publish time & short view text from YouTube search page."""
    meta = {}
    try:
        resp = requests.get(
            "https://www.youtube.com/results",
            params={"search_query": query},
            headers=YT_WEB_HEADERS,
            cookies=YT_WEB_COOKIES,
            timeout=(2.5, 4),
        )
        if resp.status_code != 200:
            return meta
        match = re.search(r"var ytInitialData = (\{.*?\});</script>", resp.text)
        if not match:
            return meta
        data = json.loads(match.group(1))
    except Exception:
        return meta

    stack = [data]
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            vr = obj.get("videoRenderer")
            if isinstance(vr, dict):
                vid = vr.get("videoId")
                if vid and VIDEO_ID.fullmatch(vid):
                    pub = " ".join(((vr.get("publishedTimeText") or {}).get("simpleText") or "").split())
                    vw = " ".join(
                        (
                            (vr.get("shortViewCountText") or {}).get("simpleText")
                            or (vr.get("viewCountText") or {}).get("simpleText")
                            or ""
                        ).split()
                    )
                    if pub or vw:
                        meta[vid] = {"published_text": pub, "views_text": vw}
            lv = obj.get("lockupViewModel")
            if isinstance(lv, dict):
                vid = lv.get("contentId")
                ctype = str(lv.get("contentType") or "")
                if vid and VIDEO_ID.fullmatch(vid) and "PLAYLIST" not in ctype:
                    rows = (
                        (lv.get("metadata") or {})
                        .get("lockupMetadataViewModel", {})
                        .get("metadata", {})
                        .get("contentMetadataViewModel", {})
                        .get("metadataRows", [])
                    )
                    parts = [
                        " ".join(((p.get("text") or {}).get("content") or "").split())
                        for r in rows
                        for p in r.get("metadataParts", [])
                    ]
                    pub = next((p for p in parts if re.search(r"\bago\b", p, re.I)), "")
                    vw = next(
                        (
                            p
                            for p in parts
                            if p != pub and (re.search(r"\bview", p, re.I) or re.fullmatch(r"[\d.,]+\s*[KMB]?", p))
                        ),
                        "",
                    )
                    if (pub or vw) and vid not in meta:
                        meta[vid] = {"published_text": pub, "views_text": vw}
            stack.extend(obj.values())
        elif isinstance(obj, list):
            stack.extend(obj)
    return meta


def _fetch_watch_publish_meta(video_id):
    """Lightweight fallback to read upload date & view count from watch HTML."""
    try:
        resp = requests.get(
            f"https://www.youtube.com/watch?v={video_id}",
            headers=YT_WEB_HEADERS,
            cookies=YT_WEB_COOKIES,
            timeout=(2.5, 3.5),
        )
        if resp.status_code != 200:
            return "", None
        html = resp.text
        m_pub = re.search(r'"(?:publishDate|uploadDate)":"([^"]+)"', html) or re.search(
            r'itemprop="(?:datePublished|uploadDate)" content="([^"]+)"', html
        )
        m_vw = re.search(r'"viewCount":"(\d+)"', html)
        return (m_pub.group(1) if m_pub else ""), (int(m_vw.group(1)) if m_vw else None)
    except Exception:
        return "", None


def _fill_missing_dates(cards, limit_fetches=8, timeout_sec=3.5):
    """Concurrently hydrate upload date on any video cards missing both published and published_text."""
    targets = [
        c for c in cards
        if c.get("kind") != "playlist"
        and not c.get("published")
        and not c.get("published_text")
        and VIDEO_ID.fullmatch(c.get("id") or "")
    ][:limit_fetches]
    if not targets:
        return cards

    pool = ThreadPoolExecutor(max_workers=min(6, len(targets)))
    try:
        fut_map = {pool.submit(_fetch_watch_publish_meta, c["id"]): c for c in targets}
        wait_futures(list(fut_map.keys()), timeout=timeout_sec)
        for fut, card in fut_map.items():
            if not fut.done():
                continue
            pub, vw = fut.result()
            if pub:
                card["published"] = pub
            if card.get("view_count") is None and vw is not None:
                card["view_count"] = vw
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    return cards


def _entry_published_iso(entry):
    ts = entry.get("timestamp") or entry.get("release_timestamp")
    if isinstance(ts, (int, float)) and ts > 0:
        return datetime.fromtimestamp(ts, tz=timezone.utc).isoformat()
    u = str(entry.get("upload_date") or "")
    if len(u) == 8 and u.isdigit():
        return f"{u[:4]}-{u[4:6]}-{u[6:8]}T00:00:00+00:00"
    return ""


@app.get("/api/suggest")
def suggest():
    """Return YouTube search autocomplete suggestions for partial queries."""
    query = request.args.get("q", "").strip()
    if not query or len(query) > 120 or re.match(r"^(?:https?://|www\.|youtu\.be/|youtube\.com/)", query, re.I):
        return jsonify({"suggestions": []})
    try:
        resp = requests.get(
            "https://suggestqueries.google.com/complete/search",
            params={"client": "firefox", "ds": "yt", "q": query},
            headers=YT_WEB_HEADERS,
            timeout=(2, 3),
        )
        if resp.status_code != 200:
            return jsonify({"suggestions": []})
        payload = resp.json()
        raw = payload[1] if isinstance(payload, list) and len(payload) > 1 and isinstance(payload[1], list) else []
        suggestions = [str(s).strip() for s in raw if isinstance(s, str) and s.strip()][:10]
        return jsonify({"suggestions": suggestions})
    except Exception:
        log.warning("Search autocomplete lookup failed")
        return jsonify({"suggestions": []})


_SEARCH_CACHE = {}
_SEARCH_CACHE_LOCK = threading.Lock()
_SEARCH_CACHE_MAX = 80
_SEARCH_CACHE_TTL = 300


@app.get("/api/search")
def search():
    query = request.args.get("q", "").strip()
    try:
        offset = max(0, min(int(request.args.get("offset", "0")), 500))
    except ValueError:
        return jsonify({"error": "Invalid result offset."}), 400
    if not query:
        return jsonify({"error": "Enter a search term."}), 400
    if len(query) > 200:
        return jsonify({"error": "Search term is too long."}), 400

    cache_key = (query.casefold(), offset)
    now = time.time()
    with _SEARCH_CACHE_LOCK:
        cached = _SEARCH_CACHE.get(cache_key)
        if cached and cached["expires_at"] > now:
            return jsonify({"results": cached["results"], "has_more": cached["has_more"]})

    try:
        page_end = offset + 11
        want_playlists = ("playlist" in query.casefold()) or offset == 0
        options = {
            "quiet": True,
            "no_warnings": True,
            "skip_download": True,
            "extract_flat": "in_playlist",
            "noplaylist": True,
            "socket_timeout": 6,
            "playliststart": 1,
            "playlistend": page_end,
        }

        def _yt_extract():
            with yt_dlp.YoutubeDL(options) as ydl:
                videos = ydl.extract_info(f"ytsearch{page_end}:{query}", download=False)
                playlists = {}
                if want_playlists:
                    try:
                        playlist_url = f"https://www.youtube.com/results?search_query={quote_plus(query)}&sp=EgIQAw%3D%3D"
                        playlists = ydl.extract_info(playlist_url, download=False) or {}
                    except Exception:
                        log.warning("Playlist search skipped for query: %s", query)
            return videos, playlists

        with ThreadPoolExecutor(max_workers=2) as pool:
            meta_fut = pool.submit(_fetch_search_meta, query)
            yt_fut = pool.submit(_yt_extract)
            videos, playlists = yt_fut.result()
            meta_map = meta_fut.result()

        video_items = _video_cards(videos.get("entries"), meta_map=meta_map)
        playlist_items = []
        for entry in playlists.get("entries") or []:
            playlist_id = entry.get("id") or entry.get("playlist_id")
            if not PLAYLIST_ID.fullmatch(playlist_id or ""):
                continue
            thumbs = entry.get("thumbnails") or []
            playlist_items.append({
                "id": playlist_id,
                "title": entry.get("title") or "YouTube playlist",
                "author": entry.get("uploader") or entry.get("channel") or "Playlist",
                "thumbnail": (thumbs[-1].get("url") if thumbs else None),
                "video_count": entry.get("playlist_count") or entry.get("view_count"),
                "kind": "playlist",
            })
        playlist_first = "playlist" in query.casefold()
        ordered = ([*playlist_items, *video_items] if playlist_first else [*video_items, *playlist_items])
        page = _fill_missing_dates(ordered[offset:offset + 10], limit_fetches=5, timeout_sec=2.0)
        has_more = len(ordered) > offset + 10

        with _SEARCH_CACHE_LOCK:
            if len(_SEARCH_CACHE) >= _SEARCH_CACHE_MAX:
                oldest = min(_SEARCH_CACHE, key=lambda k: _SEARCH_CACHE[k]["expires_at"])
                _SEARCH_CACHE.pop(oldest, None)
            _SEARCH_CACHE[cache_key] = {
                "results": page,
                "has_more": has_more,
                "expires_at": now + _SEARCH_CACHE_TTL,
            }
        return jsonify({"results": page, "has_more": has_more})
    except Exception:
        log.exception("YouTube search failed")
        return jsonify({"error": "Search is temporarily unavailable. Try again shortly."}), 502


def _video_cards(entries, exclude="", meta_map=None):
    cards = []
    meta_map = meta_map or {}
    for entry in entries or []:
        video_id = entry.get("id")
        if not VIDEO_ID.fullmatch(video_id or "") or video_id == exclude:
            continue
        m = meta_map.get(video_id) or {}
        cards.append({
            "id": video_id,
            "title": entry.get("title") or "Untitled video",
            "author": entry.get("uploader") or entry.get("channel") or "YouTube creator",
            "channel_id": entry.get("channel_id") or "",
            "channel_url": entry.get("channel_url") or entry.get("uploader_url") or "",
            "duration": entry.get("duration"),
            "view_count": entry.get("view_count"),
            "views_text": m.get("views_text") or "",
            "published": _entry_published_iso(entry),
            "published_text": m.get("published_text") or "",
            "thumbnail": f"https://i.ytimg.com/vi/{video_id}/hqdefault.jpg",
        })
    return cards


def _restore_ascending_numbered_playlist(items):
    """Fix playlists yt-dlp returns newest-first when every entry is clearly numbered backwards."""
    numbers = []
    for item in items:
        match = re.search(r"(?<!\d)(\d{1,3})\s*(?=[|:—-])", item["title"][:180])
        if not match:
            return items
        numbers.append(int(match.group(1)))
    if len(numbers) >= 3 and all(left > right for left, right in zip(numbers, numbers[1:])):
        return list(reversed(items))
    return items


def _ytsearch_enriched(query, limit=12, exclude="", timeout_sec=7):
    """Run ytsearch and HTML search-meta lookup concurrently and return enriched video cards."""
    options = {
        "quiet": True,
        "no_warnings": True,
        "skip_download": True,
        "extract_flat": "in_playlist",
        "noplaylist": True,
        "socket_timeout": timeout_sec,
        "retries": 1,
    }

    def _run_ytdlp():
        with yt_dlp.YoutubeDL(options) as ydl:
            return ydl.extract_info(f"ytsearch{limit}:{query}", download=False)

    with ThreadPoolExecutor(max_workers=2) as pool:
        meta_fut = pool.submit(_fetch_search_meta, query)
        yt_fut = pool.submit(_run_ytdlp)
        data = yt_fut.result()
        meta_map = meta_fut.result()
    cards = _video_cards(data.get("entries"), exclude, meta_map=meta_map)
    return _fill_missing_dates(cards, limit_fetches=5, timeout_sec=3.0)


@app.get("/api/related")
def related():
    query = request.args.get("q", "").strip()
    exclude = request.args.get("exclude", "")
    if not query or len(query) > 240 or not VIDEO_ID.fullmatch(exclude):
        return jsonify({"error": "Invalid related video request."}), 400
    try:
        return jsonify({"results": _ytsearch_enriched(query, limit=12, exclude=exclude, timeout_sec=8)[:10]})
    except Exception:
        log.exception("Related-video lookup failed")
        return jsonify({"error": "Related videos are temporarily unavailable."}), 502


@app.get("/api/playlist/<playlist_id>")
def playlist(playlist_id):
    if not PLAYLIST_ID.fullmatch(playlist_id or ""):
        return jsonify({"error": "Invalid YouTube playlist ID."}), 400
    try:
        with yt_dlp.YoutubeDL({"quiet": True, "no_warnings": True, "skip_download": True, "extract_flat": "in_playlist", "playlistend": 100, "socket_timeout": 10}) as ydl:
            data = ydl.extract_info(f"https://www.youtube.com/playlist?list={playlist_id}", download=False)
        items = _restore_ascending_numbered_playlist(_video_cards(data.get("entries")))
        return jsonify({"title": data.get("title") or "Playlist", "author": data.get("uploader") or data.get("channel") or "", "results": items})
    except Exception:
        log.exception("Playlist lookup failed")
        return jsonify({"error": "Playlist is temporarily unavailable."}), 502


@app.get("/api/sponsorblock/<video_id>")
def sponsorblock(video_id):
    if not VIDEO_ID.fullmatch(video_id or ""):
        return jsonify({"error": "Invalid YouTube video ID."}), 400
    prefix = hashlib.sha256(video_id.encode("utf-8")).hexdigest()[:4]
    try:
        response = requests.get(
            f"https://sponsor.ajay.app/api/skipSegments/{prefix}",
            params={"categories": json.dumps(SPONSOR_CATEGORIES), "actionType": "skip"},
            timeout=(3, 8),
        )
        if response.status_code == 404:
            return jsonify({"video_id": video_id, "segments": []})
        response.raise_for_status()
        result = []
        for video in response.json():
            if video.get("videoID") != video_id:
                continue
            for row in video.get("segments", []):
                bounds = row.get("segment") or []
                if len(bounds) != 2:
                    continue
                try:
                    start, end = float(bounds[0]), float(bounds[1])
                except (TypeError, ValueError):
                    continue
                category = row.get("category")
                if category in SPONSOR_CATEGORIES and start >= 0 and end > start:
                    result.append({"start": start, "end": end, "category": category})
        result.sort(key=lambda segment: segment["start"])
        return jsonify({"video_id": video_id, "segments": result})
    except (requests.RequestException, ValueError):
        log.exception("SponsorBlock lookup failed for %s", video_id)
        return jsonify({"error": "SponsorBlock is temporarily unavailable."}), 502


_CHAPTERS_CACHE = {}
_CHAPTERS_CACHE_LOCK = threading.Lock()
_CHAPTERS_CACHE_MAX = 150


def _format_timestamp(seconds):
    sec = max(0, int(seconds or 0))
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def _parse_timestamp_seconds(ts_str):
    parts = [p for p in str(ts_str or "").strip().split(":") if p.isdigit()]
    if len(parts) == 2:
        return int(parts[0]) * 60 + int(parts[1])
    if len(parts) == 3:
        return int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2])
    return None


def _yt_text_from_node(node):
    if not isinstance(node, dict):
        return ""
    if isinstance(node.get("simpleText"), str):
        return node["simpleText"].strip()
    if isinstance(node.get("runs"), list):
        return "".join(str(r.get("text") or "") for r in node["runs"] if isinstance(r, dict)).strip()
    return ""


def _extract_chapters_from_obj(root_obj, video_id):
    """Extract chapter list from ytInitialData or youtubei/v1/next JSON."""
    if not isinstance(root_obj, (dict, list)):
        return []
    found = []
    seen_starts = set()
    default_thumb = f"https://i.ytimg.com/vi/{video_id}/hqdefault.jpg"
    stack = [root_obj]
    while stack:
        obj = stack.pop()
        if isinstance(obj, dict):
            cr = obj.get("chapterRenderer") or obj.get("macroMarkersListItemRenderer")
            if isinstance(cr, dict):
                title = _yt_text_from_node(cr.get("title"))
                start_ms = cr.get("timeRangeStartMillis")
                start_sec = None
                if start_ms is not None:
                    try:
                        start_sec = max(0, int(start_ms) // 1000)
                    except (TypeError, ValueError):
                        start_sec = None
                if start_sec is None:
                    t_desc = _yt_text_from_node(cr.get("timeDescription"))
                    start_sec = _parse_timestamp_seconds(t_desc)
                if title and start_sec is not None and start_sec not in seen_starts:
                    thumbs = (cr.get("thumbnail") or {}).get("thumbnails") or []
                    thumb_url = (thumbs[-1].get("url") if thumbs and isinstance(thumbs[-1], dict) else "") or default_thumb
                    seen_starts.add(start_sec)
                    found.append({
                        "title": title,
                        "start": start_sec,
                        "timeText": _format_timestamp(start_sec),
                        "thumbnail": thumb_url,
                    })
            stack.extend(obj.values())
        elif isinstance(obj, list):
            stack.extend(obj)
    found.sort(key=lambda c: c["start"])
    return found


def _parse_chapters_from_text(raw_text, video_id):
    """Fallback parser for YouTube descriptions with line-by-line timestamps."""
    if not raw_text:
        return []
    plain = re.sub(r"<[^>]+>", "", str(raw_text))
    default_thumb = f"https://i.ytimg.com/vi/{video_id}/hqdefault.jpg"
    line_re = re.compile(
        r"^\s*(?:[-•*\d.)\s]{0,6})?[\[\(]?((?:\d{1,2}:)?\d{1,2}:\d{2})[\]\)]?\s*[-–—:|•]?\s*(.+?)\s*$"
    )
    items = []
    seen_starts = set()
    for line in plain.splitlines():
        m = line_re.match(line)
        if not m:
            continue
        sec = _parse_timestamp_seconds(m.group(1))
        title = re.sub(r"^[\s\-–—:|•]+|[\s\-–—:|•]+$", "", m.group(2))
        if sec is None or not title or len(title) > 140 or sec in seen_starts:
            continue
        seen_starts.add(sec)
        items.append({
            "title": title,
            "start": sec,
            "timeText": _format_timestamp(sec),
            "thumbnail": default_thumb,
        })
    items.sort(key=lambda c: c["start"])
    return items if len(items) >= 2 else []


def _extract_chapters_from_watch_html(html, video_id):
    if not html:
        return []
    m_data = re.search(r"var ytInitialData = (\{.*?\});</script>", html)
    if m_data:
        try:
            chapters = _extract_chapters_from_obj(json.loads(m_data.group(1)), video_id)
            if chapters:
                return chapters
        except Exception:
            pass
    m_desc = re.search(r'"shortDescription":"((?:\\.|[^"\\])*)"', html)
    if m_desc:
        try:
            desc = json.loads(f'"{m_desc.group(1)}"')
            chapters = _parse_chapters_from_text(desc, video_id)
            if chapters:
                return chapters
        except Exception:
            pass
    return []


def _resolve_video_chapters(video_id, watch_html=""):
    """Extract and briefly cache video chapters via youtubei/next, watch HTML, or Invidious."""
    now = time.time()
    with _CHAPTERS_CACHE_LOCK:
        cached = _CHAPTERS_CACHE.get(video_id)
        if cached and cached["expires_at"] > now:
            return cached["chapters"]

    chapters = _extract_chapters_from_watch_html(watch_html, video_id)

    if not chapters:
        try:
            nx = requests.post(
                "https://www.youtube.com/youtubei/v1/next",
                json={
                    "context": {"client": {"clientName": "WEB", "clientVersion": "2.20241101.00.00"}},
                    "videoId": video_id,
                },
                headers=YT_WEB_HEADERS,
                timeout=(3, 5),
            )
            if nx.status_code == 200:
                chapters = _extract_chapters_from_obj(nx.json(), video_id)
        except Exception:
            pass

    if not chapters and not watch_html:
        try:
            wr = requests.get(
                f"https://www.youtube.com/watch?v={video_id}",
                headers=YT_WEB_HEADERS,
                cookies=YT_WEB_COOKIES,
                timeout=(3, 5),
            )
            if wr.status_code == 200:
                chapters = _extract_chapters_from_watch_html(wr.text, video_id)
        except Exception:
            pass

    if not chapters:
        for host in _INVIDIOUS_HOSTS:
            try:
                ir = requests.get(f"{host}/api/v1/videos/{video_id}", headers=YT_WEB_HEADERS, timeout=(4, 7))
                if ir.status_code == 200:
                    idata = ir.json() or {}
                    chapters = _parse_chapters_from_text(
                        idata.get("description") or idata.get("descriptionHtml") or "",
                        video_id,
                    )
                    if chapters:
                        break
            except Exception:
                pass

    with _CHAPTERS_CACHE_LOCK:
        if len(_CHAPTERS_CACHE) >= _CHAPTERS_CACHE_MAX:
            oldest = min(_CHAPTERS_CACHE, key=lambda k: _CHAPTERS_CACHE[k]["expires_at"])
            _CHAPTERS_CACHE.pop(oldest, None)
        _CHAPTERS_CACHE[video_id] = {"chapters": chapters, "expires_at": now + (3600 if chapters else 300)}
    return chapters


@app.get("/api/chapters/<video_id>")
def video_chapters(video_id):
    if not VIDEO_ID.fullmatch(video_id or ""):
        return jsonify({"error": "Invalid YouTube video ID."}), 400
    chapters = _resolve_video_chapters(video_id)
    return jsonify({"video_id": video_id, "chapters": chapters})


@app.get("/api/video/<video_id>")
def video_info(video_id):
    if not VIDEO_ID.fullmatch(video_id or ""):
        return jsonify({"error": "Invalid YouTube video ID."}), 400

    title = ""
    author = ""
    channel_id = ""
    channel_url = ""
    duration = None
    view_count = None
    published = ""
    watch_html = ""

    def _fetch_oembed():
        oe = requests.get(
            "https://www.youtube.com/oembed",
            params={"url": f"https://www.youtube.com/watch?v={video_id}", "format": "json"},
            timeout=(3, 5),
        )
        return oe.json() if oe.status_code == 200 else {}

    def _fetch_watch_meta():
        wr = requests.get(
            f"https://www.youtube.com/watch?v={video_id}",
            headers=YT_WEB_HEADERS,
            cookies=YT_WEB_COOKIES,
            timeout=(3, 5),
        )
        return wr.text if wr.status_code == 200 else ""

    with ThreadPoolExecutor(max_workers=2) as pool:
        oe_fut = pool.submit(_fetch_oembed)
        wr_fut = pool.submit(_fetch_watch_meta)
        try:
            oe_data = oe_fut.result() or {}
            title = oe_data.get("title") or ""
            author = oe_data.get("author_name") or ""
            channel_url = oe_data.get("author_url") or ""
        except Exception:
            log.warning("oEmbed lookup failed for %s", video_id)
        try:
            html = wr_fut.result() or ""
            watch_html = html
            if html:
                m_ch = re.search(r'"channelId":"(UC[A-Za-z0-9_-]{20,30})"', html)
                if m_ch:
                    channel_id = m_ch.group(1)
                m_vw = re.search(r'"viewCount":"(\d+)"', html)
                if m_vw:
                    view_count = int(m_vw.group(1))
                m_pub = re.search(r'"(?:publishDate|uploadDate)":"([^"]+)"', html)
                if m_pub:
                    published = m_pub.group(1)
        except Exception:
            log.warning("Watch HTML meta lookup failed for %s", video_id)

    if not channel_id and channel_url:
        try:
            ch_resp = requests.get(channel_url, headers=YT_WEB_HEADERS, timeout=(3, 5))
            if ch_resp.status_code == 200:
                match = re.search(
                    r'<link[^>]+rel="canonical"[^>]+href="https://www\.youtube\.com/channel/(UC[A-Za-z0-9_-]{20,30})"',
                    ch_resp.text,
                )
                if match:
                    channel_id = match.group(1)
        except Exception:
            pass

    if not channel_id:
        try:
            options = {
                "quiet": True,
                "no_warnings": True,
                "skip_download": True,
                "extract_flat": "in_playlist",
                "noplaylist": True,
                "socket_timeout": 8,
            }
            with yt_dlp.YoutubeDL(options) as ydl:
                data = ydl.extract_info(f"https://www.youtube.com/watch?v={video_id}", download=False)
            title = title or data.get("title") or ""
            author = author or data.get("uploader") or data.get("channel") or ""
            channel_id = data.get("channel_id") or ""
            channel_url = channel_url or data.get("channel_url") or data.get("uploader_url") or ""
            duration = data.get("duration")
            view_count = view_count if view_count is not None else data.get("view_count")
            published = published or _entry_published_iso(data)
        except Exception:
            log.exception("Video metadata lookup failed for %s", video_id)

    if not title and not channel_id:
        return jsonify({"error": "Video metadata is temporarily unavailable."}), 502

    chapters = _resolve_video_chapters(video_id, watch_html=watch_html)

    return jsonify({
        "id": video_id,
        "title": title or "YouTube video",
        "author": author or "YouTube creator",
        "channel_id": channel_id,
        "channel_url": channel_url,
        "duration": duration,
        "view_count": view_count,
        "published": published,
        "thumbnail": f"https://i.ytimg.com/vi/{video_id}/hqdefault.jpg",
        "chapters": chapters,
    })


def _fetch_channel_rss(channel_id):
    if not CHANNEL_ID.fullmatch(channel_id or ""):
        return []
    try:
        resp = requests.get(
            f"https://www.youtube.com/feeds/videos.xml?channel_id={channel_id}",
            timeout=(3, 6),
        )
        if resp.status_code != 200:
            return []
        root = ET.fromstring(resp.text)
        channel_title = root.findtext("atom:title", "", RSS_NS) or "YouTube channel"
        items = []
        for entry in root.findall("atom:entry", RSS_NS)[:15]:
            vid = entry.findtext("yt:videoId", "", RSS_NS)
            if not VIDEO_ID.fullmatch(vid or ""):
                continue
            author = entry.findtext("atom:author/atom:name", "", RSS_NS) or channel_title
            stats = entry.find("media:group/media:community/media:statistics", RSS_NS)
            view_count = None
            if stats is not None:
                try:
                    view_count = int(stats.attrib.get("views", ""))
                except (TypeError, ValueError):
                    view_count = None
            items.append({
                "id": vid,
                "title": entry.findtext("atom:title", "", RSS_NS) or "Untitled video",
                "author": author,
                "channel_id": channel_id,
                "channel_url": f"https://www.youtube.com/channel/{channel_id}",
                "published": entry.findtext("atom:published", "", RSS_NS) or "",
                "view_count": view_count,
                "duration": None,
                "thumbnail": f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg",
            })
        return items
    except Exception:
        log.warning("RSS feed fetch failed for channel %s", channel_id)
        return []


@app.get("/api/channel/<channel_id>/videos")
def channel_videos(channel_id):
    if not CHANNEL_ID.fullmatch(channel_id or ""):
        return jsonify({"error": "Invalid YouTube channel ID."}), 400
    items = _fetch_channel_rss(channel_id)
    return jsonify({"channel_id": channel_id, "results": items})


@app.get("/api/subscriptions/feed")
def subscriptions_feed():
    raw = request.args.get("channels", "")
    channel_ids = []
    seen = set()
    for part in raw.split(","):
        cid = part.strip()
        if cid and cid not in seen and CHANNEL_ID.fullmatch(cid):
            seen.add(cid)
            channel_ids.append(cid)
        if len(channel_ids) >= 25:
            break
    if not channel_ids:
        return jsonify({"results": []})
    merged = []
    with ThreadPoolExecutor(max_workers=6) as pool:
        for batch in pool.map(_fetch_channel_rss, channel_ids):
            merged.extend(batch)
    merged.sort(key=lambda item: item.get("published") or "", reverse=True)
    return jsonify({"results": merged[:45]})


_NOISE_RE = re.compile(
    r"\b(?:official|video|music|audio|lyrics|lyric|4k|hd|1080p|uhd|full|version|live|shorts|feat|ft|for|the|and|with|from)\b",
    re.IGNORECASE,
)


def _build_rec_queries(history_items, max_queries=3):
    """Build diverse short search queries from recent watch history items."""
    queries = []
    seen_q = set()
    seen_authors = set()

    # Pass 1: distinct authors/creators first; Pass 2: fallback to remaining items
    ordered = []
    deferred = []
    for item in history_items[:8]:
        if not isinstance(item, dict):
            continue
        author = (item.get("author") or "").strip().casefold()
        if author and author != "youtube creator" and author not in seen_authors:
            seen_authors.add(author)
            ordered.append(item)
        else:
            deferred.append(item)

    for item in [*ordered, *deferred]:
        title = (item.get("title") or "").strip()
        author = (item.get("author") or "").strip()
        if not title or title == "YouTube video":
            continue
        cleaned = re.split(r"[|—/]", re.sub(r"[\(\[].*?[\)\]]", " ", title))[0]
        cleaned = _NOISE_RE.sub(" ", cleaned)
        words = [w for w in re.findall(r"[\w'-]+", cleaned) if len(w) > 1][:4]
        if not words:
            words = re.findall(r"[\w'-]+", title)[:4]
        base = " ".join(words).strip()
        if author and author.casefold() != "youtube creator" and author.casefold() not in base.casefold():
            q = f"{author} {base}".strip()
        else:
            q = base
        q_key = q.casefold()
        if q and q_key not in seen_q:
            seen_q.add(q_key)
            queries.append(q[:100])
        if len(queries) >= max_queries:
            break
    return queries


def _fetch_ytsearch_cards(query, limit=8):
    try:
        return _ytsearch_enriched(query, limit=limit, timeout_sec=5)
    except Exception:
        log.warning("Home recommendation search failed for query: %s", query)
        return []


@app.post("/api/home/feed")
def home_feed():
    """Return personalized Home feed: new subscription uploads + history-based suggestions."""
    payload = request.get_json(silent=True) or {}

    sub_channels = []
    seen_ch = set()
    for cid in payload.get("channels") or []:
        if isinstance(cid, str):
            cid = cid.strip()
            if cid and cid not in seen_ch and CHANNEL_ID.fullmatch(cid):
                seen_ch.add(cid)
                sub_channels.append(cid)
        if len(sub_channels) >= 25:
            break

    history_items = [x for x in (payload.get("history") or []) if isinstance(x, dict)][:8]
    exclude_ids = {
        x for x in (payload.get("exclude_ids") or [])
        if isinstance(x, str) and VIDEO_ID.fullmatch(x)
    }
    for h in history_items:
        hid = h.get("id")
        if isinstance(hid, str) and VIDEO_ID.fullmatch(hid):
            exclude_ids.add(hid)

    rec_queries = _build_rec_queries(history_items, max_queries=2)

    hist_channels = []
    for h in history_items:
        cid = (h.get("channel_id") or "").strip()
        if cid and CHANNEL_ID.fullmatch(cid) and cid not in seen_ch and cid not in hist_channels:
            hist_channels.append(cid)
        if len(hist_channels) >= 3:
            break

    sub_videos = []
    rec_buckets = []

    pool = ThreadPoolExecutor(max_workers=8)
    try:
        sub_futures = [pool.submit(_fetch_channel_rss, cid) for cid in sub_channels]
        hist_ch_futures = [pool.submit(_fetch_channel_rss, cid) for cid in hist_channels]
        search_futures = [pool.submit(_fetch_ytsearch_cards, q, 10) for q in rec_queries]
        all_futures = [*sub_futures, *hist_ch_futures, *search_futures]
        if all_futures:
            wait_futures(all_futures, timeout=12)

        for fut in sub_futures:
            if fut.done():
                sub_videos.extend(fut.result())

        for fut, cap in [*((f, 4) for f in hist_ch_futures), *((f, None) for f in search_futures)]:
            if not fut.done():
                continue
            items = [v for v in fut.result() if v["id"] not in exclude_ids]
            if cap:
                items = items[:cap]
            if items:
                rec_buckets.append(items)
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    sub_videos.sort(key=lambda item: item.get("published") or "", reverse=True)
    seen_sub = set()
    unique_subs = []
    for item in sub_videos:
        if item["id"] not in seen_sub:
            seen_sub.add(item["id"])
            unique_subs.append(item)

    sub_top_ids = {s["id"] for s in unique_subs[:12]}

    # Interleave recommendation buckets for creator/topic diversity
    recommended = []
    seen_rec = set()
    max_bucket = max((len(b) for b in rec_buckets), default=0)
    for idx in range(max_bucket):
        for bucket in rec_buckets:
            if idx >= len(bucket):
                continue
            cand = bucket[idx]
            vid = cand["id"]
            if vid in seen_rec or vid in exclude_ids or vid in sub_top_ids:
                continue
            seen_rec.add(vid)
            recommended.append(cand)
            if len(recommended) >= 16:
                break
        if len(recommended) >= 16:
            break

    return jsonify({
        "subscriptions": unique_subs[:12],
        "recommended": recommended[:16],
    })


_FORMAT_CACHE = {}
_FORMAT_CACHE_LOCK = threading.Lock()
_FORMAT_CACHE_MAX = 100
_INVIDIOUS_HOSTS = ["https://yt.chocolatemoo53.com"]
_FFMPEG_EXE = None
_FFMPEG_CHECKED = False


def _get_ffmpeg_exe():
    """Return path to system or bundled ffmpeg executable, cached after first check."""
    global _FFMPEG_EXE, _FFMPEG_CHECKED
    if _FFMPEG_CHECKED:
        return _FFMPEG_EXE
    exe = shutil.which("ffmpeg")
    if not exe:
        try:
            import imageio_ffmpeg
            exe = imageio_ffmpeg.get_ffmpeg_exe()
        except Exception:
            exe = None
    _FFMPEG_EXE = exe
    _FFMPEG_CHECKED = True
    return exe


def _url_expiry_ts(stream_url, now):
    exp_vals = parse_qs(urlparse(stream_url or "").query).get("expire", [])
    if exp_vals and exp_vals[0].isdigit():
        return int(exp_vals[0])
    return int(now + 3600)


def _safe_int(val):
    try:
        num = int(val)
        return num if num > 0 else None
    except (TypeError, ValueError):
        return None


def _parse_height(label_or_height):
    if isinstance(label_or_height, (int, float)):
        return int(label_or_height)
    m = re.search(r"(\d{3,4})p", str(label_or_height or ""))
    return int(m.group(1)) if m else None


def _extract_invidious_formats(video_id, errors=None):
    """Fetch video/audio stream URLs and metadata from Invidious API."""
    now = time.time()
    for host in _INVIDIOUS_HOSTS:
        try:
            resp = requests.get(
                f"{host}/api/v1/videos/{video_id}",
                headers=YT_WEB_HEADERS,
                timeout=(5, 12),
            )
            if resp.status_code != 200:
                if errors is not None:
                    errors.append(f"invidious:{host}:http_{resp.status_code}")
                continue
            data = resp.json()
            if not isinstance(data, dict) or not data.get("videoId"):
                if errors is not None:
                    errors.append(f"invidious:{host}:bad_json")
                continue

            progressive = {}
            for fs in data.get("formatStreams") or []:
                url = fs.get("url")
                height = _parse_height(fs.get("resolution") or fs.get("qualityLabel"))
                if not url or not height or fs.get("container") != "mp4":
                    continue
                progressive[height] = {
                    "url": url,
                    "ext": "mp4",
                    "mime": "video/mp4",
                    "size": _safe_int(fs.get("clen")),
                    "headers": {},
                }

            audio_m4a = None
            audio_webm = None
            video_mp4 = {}
            video_webm = {}

            for af in data.get("adaptiveFormats") or []:
                url = af.get("url")
                if not url:
                    continue
                ftype = str(af.get("type") or "").lower()
                container = str(af.get("container") or "").lower()
                itag = str(af.get("itag") or "")
                bitrate = _safe_int(af.get("bitrate")) or 0
                clen = _safe_int(af.get("clen"))

                if ftype.startswith("audio/"):
                    item = {
                        "url": url,
                        "mime": "audio/mp4" if ("mp4" in ftype or container == "m4a") else "audio/webm",
                        "ext": "m4a" if ("mp4" in ftype or container == "m4a") else "webm",
                        "bitrate": bitrate,
                        "size": clen,
                        "itag": itag,
                        "headers": {},
                    }
                    if item["ext"] == "m4a":
                        if not audio_m4a or itag == "140" or (audio_m4a.get("itag") != "140" and bitrate > audio_m4a["bitrate"]):
                            audio_m4a = item
                    else:
                        if not audio_webm or itag == "251" or (audio_webm.get("itag") != "251" and bitrate > audio_webm["bitrate"]):
                            audio_webm = item
                elif ftype.startswith("video/"):
                    height = _parse_height(af.get("qualityLabel") or af.get("resolution"))
                    if not height or height < 144:
                        continue
                    is_avc = "avc1" in ftype
                    is_vp9 = "vp9" in ftype or "vp09" in ftype
                    if ("mp4" in ftype or container == "mp4") and is_avc:
                        prev = video_mp4.get(height)
                        if not prev or bitrate > prev["bitrate"]:
                            video_mp4[height] = {
                                "url": url,
                                "ext": "mp4",
                                "height": height,
                                "bitrate": bitrate,
                                "size": clen,
                                "headers": {},
                            }
                    elif ("webm" in ftype or container == "webm") and is_vp9:
                        prev = video_webm.get(height)
                        if not prev or bitrate > prev["bitrate"]:
                            video_webm[height] = {
                                "url": url,
                                "ext": "webm",
                                "height": height,
                                "bitrate": bitrate,
                                "size": clen,
                                "headers": {},
                            }

            if not (progressive or video_mp4 or video_webm or audio_m4a or audio_webm):
                continue

            all_urls = [
                *[x["url"] for x in progressive.values()],
                *[x["url"] for x in video_mp4.values()],
                *[x["url"] for x in video_webm.values()],
                *([audio_m4a["url"]] if audio_m4a else []),
                *([audio_webm["url"]] if audio_webm else []),
            ]
            min_exp = min((_url_expiry_ts(u, now) for u in all_urls), default=int(now + 3600))
            return {
                "title": data.get("title") or "YouTube video",
                "author": data.get("author") or "YouTube creator",
                "duration": _safe_int(data.get("lengthSeconds")),
                "progressive": progressive,
                "video_mp4": video_mp4,
                "video_webm": video_webm,
                "audio_m4a": audio_m4a,
                "audio_webm": audio_webm,
                "expires_at": min(now + 900, min_exp - 120),
            }
        except Exception as err:
            if errors is not None:
                errors.append(f"invidious:{host}:{type(err).__name__}:{str(err)[:120]}")
            log.warning("Invidious format lookup failed on %s for %s: %s", host, video_id, err)
    return None


def _extract_ytdlp_formats(video_id, errors=None):
    """Fallback extraction via yt-dlp when Invidious is unavailable."""
    now = time.time()
    profiles = [
        {"youtube": {"player_client": ["android"]}},
        {"youtube": {"player_client": ["android_vr"]}},
    ]
    if shutil.which("node") or shutil.which("deno"):
        profiles.append(None)

    for profile in profiles:
        opts = {
            "quiet": True,
            "no_warnings": True,
            "skip_download": True,
            "socket_timeout": 5,
            "retries": 0,
            "extractor_retries": 0,
            "noplaylist": True,
            "ignore_no_formats_error": True,
        }
        if profile:
            opts["extractor_args"] = profile
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                info = ydl.extract_info(f"https://www.youtube.com/watch?v={video_id}", download=False)
            if not info or not info.get("formats"):
                continue

            req_headers = dict(info.get("http_headers") or {})
            progressive = {}
            video_mp4 = {}
            video_webm = {}
            audio_m4a = None
            audio_webm = None

            for f in info.get("formats") or []:
                url = f.get("url")
                if not url or f.get("protocol") not in ("https", "http", None):
                    continue
                vcodec = str(f.get("vcodec") or "none").lower()
                acodec = str(f.get("acodec") or "none").lower()
                ext = str(f.get("ext") or "").lower()
                height = _safe_int(f.get("height"))
                size = _safe_int(f.get("filesize") or f.get("filesize_approx"))
                tbr = int(f.get("tbr") or 0)

                if vcodec != "none" and acodec != "none" and ext == "mp4" and height:
                    progressive[height] = {
                        "url": url,
                        "ext": "mp4",
                        "mime": "video/mp4",
                        "size": size,
                        "headers": req_headers,
                    }
                elif vcodec == "none" and acodec != "none":
                    is_m4a = ext in ("m4a", "mp4") or "mp4a" in acodec or "aac" in acodec
                    item = {
                        "url": url,
                        "mime": "audio/mp4" if is_m4a else "audio/webm",
                        "ext": "m4a" if is_m4a else "webm",
                        "bitrate": tbr,
                        "size": size,
                        "itag": str(f.get("format_id") or ""),
                        "headers": req_headers,
                    }
                    if is_m4a:
                        if not audio_m4a or tbr > audio_m4a["bitrate"]:
                            audio_m4a = item
                    elif ext == "webm" or "opus" in acodec:
                        if not audio_webm or tbr > audio_webm["bitrate"]:
                            audio_webm = item
                elif vcodec != "none" and acodec == "none" and height and height >= 144:
                    if ext == "mp4" and "avc1" in vcodec:
                        prev = video_mp4.get(height)
                        if not prev or tbr > prev["bitrate"]:
                            video_mp4[height] = {
                                "url": url, "ext": "mp4", "height": height,
                                "bitrate": tbr, "size": size, "headers": req_headers,
                            }
                    elif ext == "webm" and "vp9" in vcodec:
                        prev = video_webm.get(height)
                        if not prev or tbr > prev["bitrate"]:
                            video_webm[height] = {
                                "url": url, "ext": "webm", "height": height,
                                "bitrate": tbr, "size": size, "headers": req_headers,
                            }

            if not (progressive or video_mp4 or video_webm or audio_m4a or audio_webm):
                continue

            return {
                "title": info.get("title") or "YouTube video",
                "author": info.get("uploader") or info.get("channel") or "YouTube creator",
                "duration": _safe_int(info.get("duration")),
                "progressive": progressive,
                "video_mp4": video_mp4,
                "video_webm": video_webm,
                "audio_m4a": audio_m4a,
                "audio_webm": audio_webm,
                "expires_at": now + 900,
            }
        except Exception as err:
            if errors is not None:
                errors.append(f"ytdlp:{profile}:{type(err).__name__}:{str(err)[:120]}")
            log.warning("yt-dlp format lookup failed for %s: %s", video_id, err)
    return None


def _resolve_media_formats(video_id, force_refresh=False, errors=None):
    """Extract and cache downloadable video and audio formats for a YouTube video."""
    now = time.time()
    if not force_refresh:
        with _FORMAT_CACHE_LOCK:
            cached = _FORMAT_CACHE.get(video_id)
            if cached and cached["expires_at"] > now:
                return cached

    entry = _extract_invidious_formats(video_id, errors=errors) or _extract_ytdlp_formats(video_id, errors=errors)
    if entry:
        with _FORMAT_CACHE_LOCK:
            if len(_FORMAT_CACHE) >= _FORMAT_CACHE_MAX:
                oldest = min(_FORMAT_CACHE, key=lambda k: _FORMAT_CACHE[k]["expires_at"])
                _FORMAT_CACHE.pop(oldest, None)
            _FORMAT_CACHE[video_id] = entry
    return entry


def _build_content_disposition(title, suffix, ext):
    """Build ASCII + RFC 5987 UTF-8 Content-Disposition attachment header."""
    raw = re.sub(r'[\\/:*?"<>|\r\n]+', " ", str(title or "video")).strip()
    raw = " ".join(raw.split())[:80] or "video"
    full_name = f"{raw}{suffix}.{ext}"
    ascii_base = re.sub(r"[^A-Za-z0-9._-]+", "_", raw).strip("_") or "clearplay_video"
    ascii_name = f"{ascii_base}{suffix}.{ext}"
    return f"attachment; filename=\"{ascii_name}\"; filename*=UTF-8''{quote(full_name)}"


def _relay_upstream_stream(stream_url, headers, mime_type, refresh_fn=None, content_disposition=None):
    """Relay byte-ranges from an upstream media URL cleanly to Flask client."""
    def _open(url, hdrs):
        h = dict(hdrs or {})
        range_hdr = request.headers.get("Range")
        if range_hdr:
            h["Range"] = range_hdr
        elif request.method == "HEAD":
            h["Range"] = "bytes=0-1"
        return requests.get(url, headers=h, stream=True, timeout=(6, 25))

    try:
        upstream = _open(stream_url, headers)
        if upstream.status_code in (403, 410) and refresh_fn:
            upstream.close()
            refreshed = refresh_fn()
            if not refreshed:
                return jsonify({"error": "Stream expired and could not refresh."}), 502
            stream_url, headers, mime_type = refreshed
            upstream = _open(stream_url, headers)
    except requests.RequestException:
        return jsonify({"error": "Could not reach upstream media CDN."}), 502

    if upstream.status_code not in (200, 206):
        status_code = upstream.status_code
        upstream.close()
        log.warning("Media upstream returned HTTP %s", status_code)
        return jsonify({"error": "Upstream media stream rejected request."}), 502

    resp_headers = {
        "Content-Type": upstream.headers.get("Content-Type") or mime_type,
        "Accept-Ranges": "bytes",
        "Cache-Control": "private, max-age=300",
        "Access-Control-Expose-Headers": "Content-Range, Content-Length, Accept-Ranges, Content-Disposition",
    }
    if content_disposition:
        resp_headers["Content-Disposition"] = content_disposition

    content_range = upstream.headers.get("Content-Range", "")
    if request.method == "HEAD":
        upstream.close()
        total_match = re.search(r"/(\d+)$", content_range)
        if not request.headers.get("Range") and total_match:
            resp_headers["Content-Length"] = total_match.group(1)
            return Response(status=200, headers=resp_headers)
        if content_range:
            resp_headers["Content-Range"] = content_range
        return Response(status=upstream.status_code, headers=resp_headers)

    if content_range:
        resp_headers["Content-Range"] = content_range
    if upstream.headers.get("Content-Length"):
        resp_headers["Content-Length"] = upstream.headers["Content-Length"]

    def _generate():
        try:
            for chunk in upstream.iter_content(chunk_size=65536):
                if chunk:
                    yield chunk
        finally:
            upstream.close()

    return Response(
        stream_with_context(_generate()),
        status=upstream.status_code,
        headers=resp_headers,
    )


def _stream_ffmpeg_mux(cmd, mime_type, content_disposition, retry_cmd_fn=None):
    """Run ffmpeg streaming pipe:1 with pre-flight first-chunk check and safe cleanup."""
    def _spawn_and_prime(command):
        proc = subprocess.Popen(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=65536,
        )
        first_chunk = proc.stdout.read(8192)
        if not first_chunk:
            err_txt = ""
            try:
                err_txt = (proc.stderr.read() or b"").decode("utf-8", "ignore")[:300]
            except Exception:
                pass
            try:
                proc.kill()
                proc.wait(timeout=2)
            except Exception:
                pass
            log.warning("ffmpeg produced empty output: %s", err_txt)
            return None, None
        return proc, first_chunk

    proc, first_chunk = _spawn_and_prime(cmd)
    if not proc and retry_cmd_fn:
        new_cmd = retry_cmd_fn()
        if new_cmd:
            proc, first_chunk = _spawn_and_prime(new_cmd)

    if not proc or not first_chunk:
        return jsonify({"error": "Could not prepare download stream. Try another quality or retry."}), 502

    resp_headers = {
        "Content-Type": mime_type,
        "Content-Disposition": content_disposition,
        "Cache-Control": "no-store",
        "Access-Control-Expose-Headers": "Content-Disposition",
    }

    def _generate():
        try:
            yield first_chunk
            while True:
                chunk = proc.stdout.read(65536)
                if not chunk:
                    break
                yield chunk
        finally:
            for pipe in (proc.stdout, proc.stderr):
                try:
                    if pipe:
                        pipe.close()
                except Exception:
                    pass
            try:
                if proc.poll() is None:
                    proc.terminate()
                    proc.wait(timeout=2)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass

    return Response(stream_with_context(_generate()), status=200, headers=resp_headers)


@app.route("/api/audio/<video_id>", methods=["GET", "HEAD"])
def audio_stream(video_id):
    """Relay audio-only byte ranges for native HTML5 background playback."""
    if not VIDEO_ID.fullmatch(video_id):
        return jsonify({"error": "Invalid YouTube video ID."}), 400

    prefer_opus = request.args.get("codec") == "opus"

    def _pick_audio(data):
        if not data:
            return None
        if prefer_opus and data.get("audio_webm"):
            return data["audio_webm"]
        return data.get("audio_m4a") or data.get("audio_webm")

    fmt = _resolve_media_formats(video_id, force_refresh=False)
    audio = _pick_audio(fmt)
    if not audio:
        return jsonify({"error": "Audio stream is unavailable for this video."}), 502

    def _refresh_audio():
        refreshed = _resolve_media_formats(video_id, force_refresh=True)
        item = _pick_audio(refreshed)
        return (item["url"], item.get("headers") or {}, item["mime"]) if item else None

    return _relay_upstream_stream(
        audio["url"],
        audio.get("headers") or {},
        audio["mime"],
        refresh_fn=_refresh_audio,
    )


@app.get("/api/download/options/<video_id>")
def download_options(video_id):
    """List available video (with audio) and audio-only download qualities."""
    if not VIDEO_ID.fullmatch(video_id or ""):
        return jsonify({"error": "Invalid YouTube video ID."}), 400

    errors = [] if request.args.get("debug") == "1" else None
    fmt = _resolve_media_formats(video_id, force_refresh=False, errors=errors)
    if not fmt:
        payload = {"error": "Download formats are temporarily unavailable for this video."}
        if errors is not None:
            payload["debug_errors"] = errors
        return jsonify(payload), 502

    has_ffmpeg = bool(_get_ffmpeg_exe())
    progressive = fmt.get("progressive") or {}
    video_mp4 = fmt.get("video_mp4") or {}
    video_webm = fmt.get("video_webm") or {}
    audio_m4a = fmt.get("audio_m4a")
    audio_webm = fmt.get("audio_webm")
    audio_size_m4a = (audio_m4a or {}).get("size") or 0
    audio_size_webm = (audio_webm or {}).get("size") or 0

    options = []
    seen_heights = set()

    # High-res & standard MP4 options (progressive first if matching, otherwise ffmpeg avc1+m4a mux)
    for h, label, badge in [
        (1080, "1080p Full HD", "HD"),
        (720, "720p HD", "HD"),
        (480, "480p SD", ""),
        (360, "360p Standard", ""),
        (240, "240p Data Saver", ""),
    ]:
        if h in progressive:
            prog = progressive[h]
            options.append({
                "key": f"{h}p",
                "label": label,
                "badge": badge,
                "ext": "mp4",
                "size_bytes": prog.get("size"),
                "kind": "video",
            })
            seen_heights.add(h)
        elif has_ffmpeg and h in video_mp4 and audio_m4a:
            vsize = video_mp4[h].get("size")
            options.append({
                "key": f"{h}p",
                "label": label,
                "badge": badge,
                "ext": "mp4",
                "size_bytes": (vsize + audio_size_m4a) if (vsize and audio_size_m4a) else None,
                "kind": "video",
            })
            seen_heights.add(h)

    # Ultra-HD 2K / 4K WebM options (if available & ffmpeg present)
    if has_ffmpeg and audio_webm:
        for h, label, badge in [(2160, "2160p 4K UHD", "4K"), (1440, "1440p 2K QHD", "2K")]:
            if h in video_webm and h not in seen_heights:
                vsize = video_webm[h].get("size")
                options.append({
                    "key": f"{h}p",
                    "label": label,
                    "badge": badge,
                    "ext": "webm",
                    "size_bytes": (vsize + audio_size_webm) if (vsize and audio_size_webm) else None,
                    "kind": "video",
                })
                seen_heights.add(h)

    # Audio-only options
    best_audio = audio_m4a or audio_webm
    if best_audio:
        options.append({
            "key": "audio_m4a" if best_audio["ext"] == "m4a" else "audio_webm",
            "label": f"Audio Only ({best_audio['ext'].upper()})",
            "badge": "AUDIO",
            "ext": best_audio["ext"],
            "size_bytes": best_audio.get("size"),
            "kind": "audio",
        })
        if has_ffmpeg:
            options.append({
                "key": "audio_mp3",
                "label": "Audio Only (MP3 · 192kbps)",
                "badge": "MP3",
                "ext": "mp3",
                "size_bytes": None,
                "kind": "audio",
            })

    return jsonify({
        "id": video_id,
        "title": fmt.get("title") or "YouTube video",
        "author": fmt.get("author") or "",
        "duration": fmt.get("duration"),
        "has_ffmpeg": has_ffmpeg,
        "options": options,
    })


@app.route("/api/download/<video_id>", methods=["GET", "HEAD"])
def download_media(video_id):
    """Download video (with audio) or audio-only file directly as attachment."""
    if not VIDEO_ID.fullmatch(video_id or ""):
        return jsonify({"error": "Invalid YouTube video ID."}), 400

    quality = (request.args.get("quality") or "720p").strip().lower()
    fmt = _resolve_media_formats(video_id, force_refresh=False)
    if not fmt:
        return jsonify({"error": "Download stream is unavailable for this video."}), 502

    title = fmt.get("title") or "YouTube video"
    progressive = fmt.get("progressive") or {}
    video_mp4 = fmt.get("video_mp4") or {}
    video_webm = fmt.get("video_webm") or {}
    audio_m4a = fmt.get("audio_m4a")
    audio_webm = fmt.get("audio_webm")
    ffmpeg_exe = _get_ffmpeg_exe()

    # Audio M4A / WebM direct download
    if quality in ("audio", "audio_m4a", "audio_webm"):
        best_audio = audio_m4a if (quality == "audio_m4a" or not audio_webm) else audio_webm
        if not best_audio:
            best_audio = audio_m4a or audio_webm
        if not best_audio:
            return jsonify({"error": "Audio download is unavailable."}), 502
        disp = _build_content_disposition(title, " (Audio)", best_audio["ext"])

        def _refresh_aud():
            refreshed = _resolve_media_formats(video_id, force_refresh=True)
            item = (refreshed or {}).get("audio_m4a") or (refreshed or {}).get("audio_webm")
            return (item["url"], item.get("headers") or {}, item["mime"]) if item else None

        return _relay_upstream_stream(
            best_audio["url"],
            best_audio.get("headers") or {},
            best_audio["mime"],
            refresh_fn=_refresh_aud,
            content_disposition=disp,
        )

    # Audio MP3 transcode
    if quality == "audio_mp3":
        best_audio = audio_m4a or audio_webm
        if not best_audio or not ffmpeg_exe:
            return jsonify({"error": "MP3 conversion is unavailable."}), 502
        disp = _build_content_disposition(title, " (Audio)", "mp3")
        if request.method == "HEAD":
            return Response(status=200, headers={
                "Content-Type": "audio/mpeg",
                "Content-Disposition": disp,
            })

        def _mp3_cmd(f_data):
            aud = (f_data or {}).get("audio_m4a") or (f_data or {}).get("audio_webm")
            if not aud:
                return None
            return [
                ffmpeg_exe, "-loglevel", "error",
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", aud["url"],
                "-vn", "-c:a", "libmp3lame", "-b:a", "192k",
                "-f", "mp3", "pipe:1",
            ]

        return _stream_ffmpeg_mux(
            _mp3_cmd(fmt),
            "audio/mpeg",
            disp,
            retry_cmd_fn=lambda: _mp3_cmd(_resolve_media_formats(video_id, force_refresh=True)),
        )

    # Determine target height
    req_height = _parse_height(quality)
    if quality == "best" or not req_height:
        available_heights = sorted({*progressive.keys(), *video_mp4.keys()}, reverse=True)
        req_height = next((h for h in available_heights if h <= 1080), available_heights[0] if available_heights else 360)

    # Pick closest available height if exact isn't present
    if req_height in progressive:
        prog = progressive[req_height]
        disp = _build_content_disposition(title, f" ({req_height}p)", "mp4")

        def _refresh_prog():
            refreshed = _resolve_media_formats(video_id, force_refresh=True)
            item = ((refreshed or {}).get("progressive") or {}).get(req_height)
            return (item["url"], item.get("headers") or {}, "video/mp4") if item else None

        return _relay_upstream_stream(
            prog["url"], prog.get("headers") or {}, "video/mp4",
            refresh_fn=_refresh_prog, content_disposition=disp,
        )

    # High-res WebM (1440p / 2160p)
    if req_height >= 1440 and req_height in video_webm and audio_webm and ffmpeg_exe:
        disp = _build_content_disposition(title, f" ({req_height}p)", "webm")
        if request.method == "HEAD":
            return Response(status=200, headers={"Content-Type": "video/webm", "Content-Disposition": disp})

        def _webm_cmd(f_data):
            v = ((f_data or {}).get("video_webm") or {}).get(req_height)
            a = (f_data or {}).get("audio_webm")
            if not v or not a:
                return None
            return [
                ffmpeg_exe, "-loglevel", "error",
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", v["url"],
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", a["url"],
                "-map", "0:v:0", "-map", "1:a:0",
                "-c:v", "copy", "-c:a", "copy",
                "-f", "webm", "pipe:1",
            ]

        return _stream_ffmpeg_mux(
            _webm_cmd(fmt), "video/webm", disp,
            retry_cmd_fn=lambda: _webm_cmd(_resolve_media_formats(video_id, force_refresh=True)),
        )

    # Standard / HD MP4 mux (avc1 + m4a)
    mp4_heights = sorted(video_mp4.keys(), reverse=True)
    chosen_h = req_height if req_height in video_mp4 else (
        next((h for h in mp4_heights if h <= req_height), mp4_heights[0] if mp4_heights else None)
    )
    if chosen_h and audio_m4a and ffmpeg_exe:
        disp = _build_content_disposition(title, f" ({chosen_h}p)", "mp4")
        if request.method == "HEAD":
            return Response(status=200, headers={"Content-Type": "video/mp4", "Content-Disposition": disp})

        def _mp4_cmd(f_data):
            v = ((f_data or {}).get("video_mp4") or {}).get(chosen_h)
            a = (f_data or {}).get("audio_m4a")
            if not v or not a:
                return None
            return [
                ffmpeg_exe, "-loglevel", "error",
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", v["url"],
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", a["url"],
                "-map", "0:v:0", "-map", "1:a:0",
                "-c:v", "copy", "-c:a", "copy",
                "-movflags", "frag_keyframe+empty_moov+default_base_moof",
                "-f", "mp4", "pipe:1",
            ]

        return _stream_ffmpeg_mux(
            _mp4_cmd(fmt), "video/mp4", disp,
            retry_cmd_fn=lambda: _mp4_cmd(_resolve_media_formats(video_id, force_refresh=True)),
        )

    # Ultimate fallback: any available progressive stream
    if progressive:
        fb_h = sorted(progressive.keys(), reverse=True)[0]
        prog = progressive[fb_h]
        disp = _build_content_disposition(title, f" ({fb_h}p)", "mp4")
        return _relay_upstream_stream(prog["url"], prog.get("headers") or {}, "video/mp4", content_disposition=disp)

    return jsonify({"error": "No compatible download stream found for this video."}), 502


def _is_trusted_media_url(raw_url):
    """Verify URL points strictly to HTTPS googlevideo.com CDN to prevent SSRF."""
    if not raw_url or len(raw_url) > 4096:
        return False
    try:
        parsed = urlparse(raw_url)
        host = (parsed.hostname or "").lower()
        return parsed.scheme == "https" and (host == "googlevideo.com" or host.endswith(".googlevideo.com"))
    except Exception:
        return False


@app.route("/api/download/mux", methods=["POST", "GET"])
def download_mux_direct():
    """Mux or relay browser-resolved googlevideo.com video/audio streams."""
    data = request.get_json(silent=True) or request.form or request.args
    v_url = (data.get("v_url") or "").strip()
    a_url = (data.get("a_url") or "").strip()
    title = (data.get("title") or "YouTube video").strip()
    quality = (data.get("quality") or "720p").strip().lower()
    ext = (data.get("ext") or "mp4").strip().lower()

    if v_url and not _is_trusted_media_url(v_url):
        return jsonify({"error": "Invalid video stream host."}), 400
    if a_url and not _is_trusted_media_url(a_url):
        return jsonify({"error": "Invalid audio stream host."}), 400
    if not v_url and not a_url:
        return jsonify({"error": "Missing stream URL."}), 400

    if (data.get("check") or "").strip() == "1":
        probe_url = a_url or v_url
        try:
            probe = requests.get(probe_url, headers={"Range": "bytes=0-1"}, stream=True, timeout=(4, 6))
            code = probe.status_code
            probe.close()
            if code in (200, 206):
                return jsonify({"ok": True})
            return jsonify({"error": f"YouTube CDN rejected server request (HTTP {code})."}), 502
        except requests.RequestException as err:
            return jsonify({"error": f"Server could not reach YouTube CDN: {type(err).__name__}"}), 502

    ffmpeg_exe = _get_ffmpeg_exe()

    # Audio-only M4A / WebM direct relay
    if quality in ("audio", "audio_m4a", "audio_webm") and a_url and not v_url:
        out_ext = "webm" if ext == "webm" else "m4a"
        mime = "audio/webm" if out_ext == "webm" else "audio/mp4"
        disp = _build_content_disposition(title, " (Audio)", out_ext)
        return _relay_upstream_stream(a_url, {}, mime, content_disposition=disp)

    # Audio-only MP3 transcode
    if quality == "audio_mp3" and a_url and ffmpeg_exe:
        disp = _build_content_disposition(title, " (Audio)", "mp3")
        cmd = [
            ffmpeg_exe, "-loglevel", "error",
            "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
            "-i", a_url,
            "-vn", "-c:a", "libmp3lame", "-b:a", "192k",
            "-f", "mp3", "pipe:1",
        ]
        return _stream_ffmpeg_mux(cmd, "audio/mpeg", disp)

    # Progressive single-stream MP4
    if v_url and not a_url:
        disp = _build_content_disposition(title, f" ({quality})", "mp4")
        return _relay_upstream_stream(v_url, {}, "video/mp4", content_disposition=disp)

    # Mux adaptive video + audio
    if v_url and a_url and ffmpeg_exe:
        if ext == "webm":
            disp = _build_content_disposition(title, f" ({quality})", "webm")
            cmd = [
                ffmpeg_exe, "-loglevel", "error",
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", v_url,
                "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
                "-i", a_url,
                "-map", "0:v:0", "-map", "1:a:0",
                "-c:v", "copy", "-c:a", "copy",
                "-f", "webm", "pipe:1",
            ]
            return _stream_ffmpeg_mux(cmd, "video/webm", disp)

        disp = _build_content_disposition(title, f" ({quality})", "mp4")
        cmd = [
            ffmpeg_exe, "-loglevel", "error",
            "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
            "-i", v_url,
            "-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "3",
            "-i", a_url,
            "-map", "0:v:0", "-map", "1:a:0",
            "-c:v", "copy", "-c:a", "copy",
            "-movflags", "frag_keyframe+empty_moov+default_base_moof",
            "-f", "mp4", "pipe:1",
        ]
        return _stream_ffmpeg_mux(cmd, "video/mp4", disp)

    return jsonify({"error": "Download muxing is unavailable."}), 502


_DRIVE_TICKETS = {}
_DRIVE_TICKET_LOCK = threading.Lock()
_DRIVE_TICKET_MAX = 40
_DRIVE_TICKET_TTL = 14400
_DRIVE_FILE_ID = re.compile(r"^[A-Za-z0-9_-]{8,120}$")


@app.post("/api/drive/ticket")
def create_drive_stream_ticket():
    """Register a short-lived opaque streaming ticket for a Google Drive file."""
    data = request.get_json(silent=True) or request.form or {}
    file_id = str(data.get("fileId") or data.get("file_id") or "").strip()
    access_token = str(data.get("accessToken") or data.get("access_token") or "").strip()
    mime_type = str(data.get("mimeType") or data.get("mime_type") or "video/mp4").strip() or "video/mp4"
    name = str(data.get("name") or "video.mp4").strip() or "video.mp4"

    if not _DRIVE_FILE_ID.fullmatch(file_id):
        return jsonify({"error": "Invalid Google Drive file ID."}), 400
    if len(access_token) < 20 or len(access_token) > 4096:
        return jsonify({"error": "Missing Google Drive access token."}), 400

    now = time.time()
    ticket = secrets.token_urlsafe(24)
    with _DRIVE_TICKET_LOCK:
        expired = [k for k, v in _DRIVE_TICKETS.items() if v["expires_at"] <= now]
        for k in expired:
            _DRIVE_TICKETS.pop(k, None)
        while len(_DRIVE_TICKETS) >= _DRIVE_TICKET_MAX:
            oldest = min(_DRIVE_TICKETS, key=lambda k: _DRIVE_TICKETS[k]["expires_at"])
            _DRIVE_TICKETS.pop(oldest, None)
        _DRIVE_TICKETS[ticket] = {
            "file_id": file_id,
            "access_token": access_token,
            "mime_type": mime_type if mime_type.startswith("video/") or mime_type.startswith("audio/") else "video/mp4",
            "name": name,
            "expires_at": now + _DRIVE_TICKET_TTL,
        }
    return jsonify({"ticket": ticket, "stream_path": f"/api/drive/stream/{ticket}"})


_DRIVE_HTTP_LOCAL = threading.local()


def _get_drive_http_session():
    """Return a thread-local keep-alive Session for Google Drive API transfers."""
    sess = getattr(_DRIVE_HTTP_LOCAL, "session", None)
    if sess is None:
        sess = requests.Session()
        adapter = HTTPAdapter(pool_connections=16, pool_maxsize=16)
        sess.mount("https://", adapter)
        sess.mount("http://", adapter)
        _DRIVE_HTTP_LOCAL.session = sess
    return sess


@app.route("/api/drive/stream/<ticket>", methods=["GET", "HEAD"])
def stream_drive_media(ticket):
    """Stream original-quality Google Drive video with HTTP Range support."""
    now = time.time()
    with _DRIVE_TICKET_LOCK:
        entry = _DRIVE_TICKETS.get(ticket or "")
        if entry and entry["expires_at"] <= now:
            _DRIVE_TICKETS.pop(ticket, None)
            entry = None

    if not entry:
        return jsonify({"error": "Drive stream session expired. Refresh or reconnect Google Drive."}), 401

    drive_url = f"https://www.googleapis.com/drive/v3/files/{quote(entry['file_id'])}?alt=media&acknowledgeAbuse=true"
    token_to_use = entry["access_token"]
    if entry.get("is_host_room"):
        try:
            token_to_use = _get_host_drive_access_token()
            entry["access_token"] = token_to_use
        except Exception:
            pass

    req_headers = {"Authorization": f"Bearer {token_to_use}"}
    range_hdr = request.headers.get("Range")
    if range_hdr:
        req_headers["Range"] = range_hdr

    sess = _get_drive_http_session()
    try:
        upstream = sess.get(drive_url, headers=req_headers, stream=True, timeout=(6, 30))
        if upstream.status_code == 401 and entry.get("is_host_room"):
            upstream.close()
            token_to_use = _get_host_drive_access_token(force_refresh=True)
            entry["access_token"] = token_to_use
            req_headers["Authorization"] = f"Bearer {token_to_use}"
            upstream = sess.get(drive_url, headers=req_headers, stream=True, timeout=(6, 30))
    except requests.RequestException as err:
        return jsonify({"error": f"Could not connect to Google Drive: {type(err).__name__}"}), 502

    if upstream.status_code not in (200, 206):
        code = upstream.status_code
        upstream.close()
        return jsonify({"error": f"Google Drive returned HTTP {code}."}), 502 if code >= 500 else code

    resp_headers = {
        "Accept-Ranges": "bytes",
        "Cache-Control": "no-store",
        "Content-Type": upstream.headers.get("Content-Type") or entry["mime_type"],
    }
    for h in ("Content-Length", "Content-Range"):
        if upstream.headers.get(h):
            resp_headers[h] = upstream.headers[h]
    if request.args.get("download") == "1":
        raw_name = str(entry.get("name") or "video.mp4")
        base_name, raw_ext = os.path.splitext(raw_name)
        dl_ext = raw_ext.lstrip(".").lower() if raw_ext else "mp4"
        resp_headers["Content-Disposition"] = _build_content_disposition(base_name or raw_name, "", dl_ext)

    if request.method == "HEAD":
        upstream.close()
        return Response(status=upstream.status_code, headers=resp_headers)

    def _generate():
        try:
            for chunk in upstream.iter_content(chunk_size=1048576):
                if chunk:
                    yield chunk
        finally:
            upstream.close()

    return Response(stream_with_context(_generate()), status=upstream.status_code, headers=resp_headers)


# ==================== SHARED HOST DRIVE ROOMS ====================

GOOGLE_CLIENT_ID = os.getenv("GOOGLE_CLIENT_ID", "").strip()
GOOGLE_CLIENT_SECRET = os.getenv("GOOGLE_CLIENT_SECRET", "").strip()
GOOGLE_DRIVE_API_KEY = os.getenv("GOOGLE_DRIVE_API_KEY", "").strip()
_HOST_DRIVE_LOCK = threading.Lock()
_HOST_DRIVE_REFRESH_TOKEN = os.getenv("GOOGLE_DRIVE_REFRESH_TOKEN", "").strip()
_HOST_ACCESS_CACHE = {"token": "", "expires_at": 0.0}
_HOST_OAUTH_STATES = {}
_PUBLIC_READ_LOCK = threading.Lock()
_PUBLIC_READ_FILES = set()
ROOM_DRIVE_SCOPE = "https://www.googleapis.com/auth/drive.file"
ROOM_ROOT_FOLDER_NAME = "Clearplay Rooms"
ROOM_CODE_RE = re.compile(r"^[A-Z0-9]{4,16}$")
PIN_HASH_RE = re.compile(r"^(?:[a-f0-9]{64}|)$")


def _ensure_drive_anyone_reader(token, file_id):
    """Ensure a verified Room file is readable directly via Drive API key without routing bytes through backend."""
    if not file_id or not token:
        return False
    with _PUBLIC_READ_LOCK:
        if file_id in _PUBLIC_READ_FILES:
            return True
    sess = _get_drive_http_session()
    try:
        perm_list = sess.get(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/permissions",
            params={"fields": "permissions(id,type,role)"},
            headers={"Authorization": f"Bearer {token}"},
            timeout=(5, 10),
        )
        if perm_list.ok:
            for p in perm_list.json().get("permissions") or []:
                if p.get("type") == "anyone" and p.get("role") in ("reader", "commenter", "writer", "owner"):
                    with _PUBLIC_READ_LOCK:
                        if len(_PUBLIC_READ_FILES) > 2000:
                            _PUBLIC_READ_FILES.clear()
                        _PUBLIC_READ_FILES.add(file_id)
                    return True
        add_perm = sess.post(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/permissions",
            params={"sendNotificationEmail": "false"},
            headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
            json={"role": "reader", "type": "anyone"},
            timeout=(5, 12),
        )
        if add_perm.ok or add_perm.status_code == 409:
            with _PUBLIC_READ_LOCK:
                if len(_PUBLIC_READ_FILES) > 2000:
                    _PUBLIC_READ_FILES.clear()
                _PUBLIC_READ_FILES.add(file_id)
            return True
    except Exception:
        pass
    return False


def _safe_redirect_origin(raw_origin):
    fallback = "https://clearplay-yt.web.app"
    raw = str(raw_origin or "").strip().rstrip("/")
    if not raw:
        return fallback
    try:
        parsed = urlparse(raw)
        host = (parsed.hostname or "").lower()
        if parsed.scheme == "https" and host in ("clearplay-yt.web.app", "clearplay-yt.firebaseapp.com"):
            return f"{parsed.scheme}://{parsed.netloc}"
        if parsed.scheme in ("http", "https") and host in ("localhost", "127.0.0.1"):
            return f"{parsed.scheme}://{parsed.netloc}"
    except Exception:
        pass
    return fallback


def _build_host_oauth_callback_url():
    root = request.url_root.rstrip("/")
    if request.headers.get("X-Forwarded-Proto", "").lower() == "https" or ".onrender.com" in root:
        root = re.sub(r"^http://", "https://", root)
    return f"{root}/api/rooms/host-oauth/callback"


def _get_host_drive_access_token(force_refresh=False):
    """Exchange host refresh_token for a fresh Google Drive access_token."""
    now = time.time()
    with _HOST_DRIVE_LOCK:
        if not force_refresh and _HOST_ACCESS_CACHE["token"] and _HOST_ACCESS_CACHE["expires_at"] > now + 60:
            return _HOST_ACCESS_CACHE["token"]
        if not (GOOGLE_CLIENT_ID and GOOGLE_CLIENT_SECRET):
            raise RuntimeError("Host OAuth client credentials (GOOGLE_CLIENT_ID / GOOGLE_CLIENT_SECRET) are not configured on server.")
        if not _HOST_DRIVE_REFRESH_TOKEN:
            raise RuntimeError("Host 400 GB Google Drive is not authorized yet.")

        resp = requests.post(
            "https://oauth2.googleapis.com/token",
            data={
                "client_id": GOOGLE_CLIENT_ID,
                "client_secret": GOOGLE_CLIENT_SECRET,
                "refresh_token": _HOST_DRIVE_REFRESH_TOKEN,
                "grant_type": "refresh_token",
            },
            timeout=(5, 12),
        )
        if not resp.ok:
            detail = resp.text[:200]
            raise RuntimeError(f"Host Drive token refresh failed (HTTP {resp.status_code}): {detail}")
        payload = resp.json()
        tok = payload.get("access_token") or ""
        if not tok:
            raise RuntimeError("Google OAuth did not return an access_token.")
        expires_in = int(payload.get("expires_in") or 3500)
        _HOST_ACCESS_CACHE["token"] = tok
        _HOST_ACCESS_CACHE["expires_at"] = now + max(120, expires_in - 90)
        return tok


def _ensure_host_drive_folder(token, name, parent_id=None, app_props=None):
    """Find or create a folder inside the Host's Google Drive."""
    clauses = [
        f"name='{name.replace(chr(39), '')}'",
        "mimeType='application/vnd.google-apps.folder'",
        "trashed=false",
    ]
    if parent_id:
        clauses.append(f"'{parent_id}' in parents")
    q = " and ".join(clauses)
    headers = {"Authorization": f"Bearer {token}"}

    list_resp = requests.get(
        "https://www.googleapis.com/drive/v3/files",
        params={"q": q, "fields": "files(id,name,appProperties)"},
        headers=headers,
        timeout=(5, 12),
    )
    if list_resp.ok:
        files = list_resp.json().get("files") or []
        if files:
            return files[0]["id"]

    body = {"name": name, "mimeType": "application/vnd.google-apps.folder"}
    if parent_id:
        body["parents"] = [parent_id]
    if app_props:
        body["appProperties"] = app_props

    create_resp = requests.post(
        "https://www.googleapis.com/drive/v3/files",
        params={"fields": "id,name,appProperties"},
        headers={**headers, "Content-Type": "application/json"},
        json=body,
        timeout=(5, 12),
    )
    if not create_resp.ok:
        raise RuntimeError(f"Could not create Drive folder (HTTP {create_resp.status_code}): {create_resp.text[:160]}")
    return create_resp.json()["id"]


def _verify_room_folder(token, drive_folder_id, room_code, pin_hash):
    """Verify room folder exists on Host Drive and matches roomCode + pinHash."""
    if not _DRIVE_FILE_ID.fullmatch(drive_folder_id or ""):
        raise PermissionError("Invalid room Drive folder ID.")
    if not ROOM_CODE_RE.fullmatch(room_code or ""):
        raise PermissionError("Invalid room code.")
    if not PIN_HASH_RE.fullmatch(pin_hash or ""):
        raise PermissionError("Invalid PIN hash format.")

    resp = requests.get(
        f"https://www.googleapis.com/drive/v3/files/{quote(drive_folder_id)}",
        params={"fields": "id,name,mimeType,trashed,appProperties"},
        headers={"Authorization": f"Bearer {token}"},
        timeout=(5, 12),
    )
    if not resp.ok:
        raise PermissionError(f"Room folder inaccessible (HTTP {resp.status_code}).")
    meta = resp.json()
    if meta.get("trashed"):
        raise PermissionError("This room has been deleted.")
    props = meta.get("appProperties") or {}
    if props.get("roomCode") != room_code:
        raise PermissionError("Room code does not match Drive folder.")
    expected_pin = props.get("pinHash") or ""
    if expected_pin and expected_pin != (pin_hash or ""):
        raise PermissionError("Incorrect Room PIN.")
    return meta


@app.get("/api/rooms/status")
def rooms_status():
    """Report whether Host Drive OAuth is configured and connected."""
    configured = bool(GOOGLE_CLIENT_ID and GOOGLE_CLIENT_SECRET)
    host_connected = bool(_HOST_DRIVE_REFRESH_TOKEN)
    callback_url = _build_host_oauth_callback_url()
    quota = None
    host_email = ""
    error_msg = ""

    if configured and host_connected:
        try:
            tok = _get_host_drive_access_token()
            about = requests.get(
                "https://www.googleapis.com/drive/v3/about",
                params={"fields": "storageQuota,user(emailAddress,displayName)"},
                headers={"Authorization": f"Bearer {tok}"},
                timeout=(4, 8),
            )
            if about.ok:
                data = about.json()
                quota = data.get("storageQuota")
                host_email = ((data.get("user") or {}).get("emailAddress") or "")
            else:
                error_msg = f"Drive API returned HTTP {about.status_code}"
        except Exception as err:
            error_msg = str(err)

    return jsonify({
        "configured": configured,
        "host_connected": host_connected,
        "has_env_refresh": bool(os.getenv("GOOGLE_DRIVE_REFRESH_TOKEN", "").strip()),
        "direct_room_stream": bool(GOOGLE_DRIVE_API_KEY),
        "callback_url": callback_url,
        "host_email": host_email,
        "quota": quota,
        "error": error_msg,
    })


@app.get("/api/rooms/host-oauth/start")
def rooms_host_oauth_start():
    """Redirect Host user to Google OAuth consent screen for permanent offline Drive access."""
    if not (GOOGLE_CLIENT_ID and GOOGLE_CLIENT_SECRET):
        return jsonify({"error": "Set GOOGLE_CLIENT_ID and GOOGLE_CLIENT_SECRET on the backend server first."}), 400

    state = secrets.token_urlsafe(24)
    redirect_origin = _safe_redirect_origin(request.args.get("redirect"))
    now = time.time()
    with _HOST_DRIVE_LOCK:
        for k in [k for k, v in _HOST_OAUTH_STATES.items() if v["expires_at"] <= now]:
            _HOST_OAUTH_STATES.pop(k, None)
        _HOST_OAUTH_STATES[state] = {"redirect_origin": redirect_origin, "expires_at": now + 600}

    callback_url = _build_host_oauth_callback_url()
    auth_url = (
        "https://accounts.google.com/o/oauth2/v2/auth?"
        f"client_id={quote(GOOGLE_CLIENT_ID)}"
        f"&redirect_uri={quote(callback_url, safe='')}"
        "&response_type=code"
        f"&scope={quote(ROOM_DRIVE_SCOPE, safe='')}"
        "&access_type=offline"
        "&prompt=consent%20select_account"
        "&include_granted_scopes=true"
        f"&state={quote(state)}"
    )
    return Response(status=302, headers={"Location": auth_url})


@app.get("/api/rooms/host-oauth/callback")
def rooms_host_oauth_callback():
    """Handle Google OAuth callback and display permanent GOOGLE_DRIVE_REFRESH_TOKEN for Render."""
    global _HOST_DRIVE_REFRESH_TOKEN
    err = request.args.get("error")
    code = request.args.get("code")
    state = request.args.get("state")

    with _HOST_DRIVE_LOCK:
        state_entry = _HOST_OAUTH_STATES.pop(state or "", None)
    if not state_entry or state_entry["expires_at"] <= time.time():
        return Response("<h3>Invalid or expired OAuth state. Please start again from Clearplay.</h3>", status=400, mimetype="text/html")

    origin = state_entry["redirect_origin"]
    if err or not code:
        return Response(f"<h3>Authorization cancelled or failed: {html.escape(str(err or 'missing code'))}</h3>", status=400, mimetype="text/html")

    callback_url = _build_host_oauth_callback_url()
    token_resp = requests.post(
        "https://oauth2.googleapis.com/token",
        data={
            "code": code,
            "client_id": GOOGLE_CLIENT_ID,
            "client_secret": GOOGLE_CLIENT_SECRET,
            "redirect_uri": callback_url,
            "grant_type": "authorization_code",
        },
        timeout=(5, 15),
    )
    if not token_resp.ok:
        return Response(f"<h3>Token exchange failed: {html.escape(token_resp.text[:300])}</h3>", status=400, mimetype="text/html")

    payload = token_resp.json()
    refresh_token = payload.get("refresh_token") or ""
    access_token = payload.get("access_token") or ""
    if not refresh_token:
        return Response(
            "<h3>Google did not issue a refresh_token.</h3><p>Revoke Clearplay access at <a href='https://myaccount.google.com/permissions'>Google Permissions</a> and retry.</p>",
            status=400,
            mimetype="text/html",
        )

    with _HOST_DRIVE_LOCK:
        _HOST_DRIVE_REFRESH_TOKEN = refresh_token
        _HOST_ACCESS_CACHE["token"] = access_token
        _HOST_ACCESS_CACHE["expires_at"] = time.time() + max(120, int(payload.get("expires_in") or 3500) - 90)

    safe_tok = html.escape(refresh_token)
    back_url = html.escape(f"{origin}/?tab=rooms")
    return Response(
        f"""<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Clearplay Host Drive Connected</title>
<style>
  body{{background:#07090f;color:#f3f6fc;font-family:system-ui,sans-serif;display:grid;place-items:center;min-height:100vh;margin:0;padding:20px}}
  .box{{max-width:540px;width:100%;background:#121724;border:1px solid rgba(46,242,184,.35);border-radius:20px;padding:24px;box-shadow:0 24px 60px rgba(0,0,0,.6)}}
  h2{{margin:0 0 10px;color:#2ef2b8}}
  p{{color:#9fb0cc;font-size:14px;line-height:1.55}}
  textarea{{width:100%;box-sizing:border-box;background:#07090f;color:#fff;border:1px solid rgba(255,255,255,.16);border-radius:12px;padding:12px;font-family:monospace;font-size:12px;margin:10px 0}}
  .row{{display:flex;gap:10px;flex-wrap:wrap;margin-top:12px}}
  button,a{{padding:10px 16px;border-radius:12px;font-weight:700;font-size:13.5px;text-decoration:none;cursor:pointer;border:0}}
  .prim{{background:linear-gradient(135deg,#5efce8,#2ef2b8);color:#041d15}}
  .sec{{background:rgba(255,255,255,.08);color:#f3f6fc}}
</style></head><body><div class="box">
  <h2>Host 400 GB Drive Connected!</h2>
  <p>Your Drive is active right now! To keep it connected permanently even after Render sleeps or restarts, copy this token and add it to Render &rarr; Environment as <strong>GOOGLE_DRIVE_REFRESH_TOKEN</strong>:</p>
  <textarea id="rtok" rows="3" readonly>{safe_tok}</textarea>
  <div class="row">
    <button class="sec" onclick="navigator.clipboard.writeText(document.getElementById('rtok').value);this.textContent='Copied!';">Copy Refresh Token</button>
    <a class="prim" href="{back_url}">Return to Clearplay Rooms &rarr;</a>
  </div>
</div></body></html>""",
        status=200,
        mimetype="text/html",
    )


@app.post("/api/rooms/create")
def rooms_create():
    """Create a dedicated Host Drive folder for a new shared Watch Room."""
    data = request.get_json(silent=True) or {}
    room_name = str(data.get("roomName") or "Watch Room").strip()[:60] or "Watch Room"
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    if not PIN_HASH_RE.fullmatch(pin_hash):
        return jsonify({"error": "Invalid PIN hash."}), 400

    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    room_code = "".join(secrets.choice(alphabet) for _ in range(6))
    try:
        tok = _get_host_drive_access_token()
        root_id = _ensure_host_drive_folder(tok, ROOM_ROOT_FOLDER_NAME)
        folder_id = _ensure_host_drive_folder(
            tok,
            f"Room {room_code} - {room_name}",
            parent_id=root_id,
            app_props={
                "clearplayRoom": "1",
                "roomCode": room_code,
                "roomName": room_name[:60],
                "pinHash": pin_hash,
            },
        )
        return jsonify({
            "roomCode": room_code,
            "roomName": room_name,
            "driveFolderId": folder_id,
            "pinHash": pin_hash,
        })
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/verify")
def rooms_verify():
    """Verify Room PIN hash and access against Host Google Drive."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)
        return jsonify({"ok": True})
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/upload-init")
def rooms_upload_init():
    """Create a browser-direct Google Drive resumable upload session URI inside the Room folder."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    file_name = str(data.get("fileName") or "video.mp4").strip()[:180] or "video.mp4"
    mime_type = str(data.get("mimeType") or "video/mp4").strip() or "video/mp4"
    uploader_name = str(data.get("uploaderName") or "Room Member").strip()[:60]
    try:
        file_size = int(data.get("fileSize") or 0)
    except (TypeError, ValueError):
        file_size = 0

    if file_size <= 0:
        return jsonify({"error": "Invalid file size."}), 400

    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)

        headers = {
            "Authorization": f"Bearer {tok}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Type": mime_type,
            "X-Upload-Content-Length": str(file_size),
        }
        client_origin = _safe_redirect_origin(request.headers.get("Origin"))
        if client_origin:
            headers["Origin"] = client_origin

        init_resp = requests.post(
            "https://www.googleapis.com/upload/drive/v3/files",
            params={
                "uploadType": "resumable",
                "fields": "id,name,size,mimeType,createdTime,videoMediaMetadata",
            },
            headers=headers,
            json={
                "name": file_name,
                "parents": [folder_id],
                "description": f"Uploaded to Clearplay Room {room_code} by {uploader_name}",
                "appProperties": {"roomCode": room_code, "uploadedBy": uploader_name[:60]},
            },
            timeout=(6, 15),
        )
        if not init_resp.ok:
            return jsonify({"error": f"Drive upload init failed (HTTP {init_resp.status_code}): {init_resp.text[:160]}"}), 502
        session_url = init_resp.headers.get("Location") or ""
        if not session_url:
            return jsonify({"error": "Google Drive did not return a resumable upload session URL."}), 502
        return jsonify({"sessionUrl": session_url})
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/list-files")
def rooms_list_files():
    """List video files currently inside a Room folder on Host Google Drive."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)
        resp = requests.get(
            "https://www.googleapis.com/drive/v3/files",
            params={
                "q": f"'{folder_id}' in parents and trashed=false",
                "orderBy": "createdTime desc",
                "fields": "files(id,name,size,mimeType,createdTime,videoMediaMetadata,thumbnailLink,appProperties)",
            },
            headers={"Authorization": f"Bearer {tok}"},
            timeout=(5, 15),
        )
        if not resp.ok:
            return jsonify({"error": f"Could not list room files (HTTP {resp.status_code})."}), 502
        return jsonify({"files": resp.json().get("files") or []})
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/stream-ticket")
def rooms_stream_ticket():
    """Mint a temporary streaming ticket for a file inside a verified Room folder."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    file_id = str(data.get("fileId") or "").strip()
    if not _DRIVE_FILE_ID.fullmatch(file_id):
        return jsonify({"error": "Invalid Drive file ID."}), 400

    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)
        f_resp = requests.get(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
            params={"fields": "id,name,mimeType,parents,trashed"},
            headers={"Authorization": f"Bearer {tok}"},
            timeout=(5, 12),
        )
        if not f_resp.ok:
            return jsonify({"error": f"Room file inaccessible (HTTP {f_resp.status_code})."}), 404
        f_meta = f_resp.json()
        if f_meta.get("trashed") or folder_id not in (f_meta.get("parents") or []):
            return jsonify({"error": "This file does not belong to this Room."}), 403

        mime_type = str(f_meta.get("mimeType") or "video/mp4")
        name = str(f_meta.get("name") or "video.mp4")
        safe_mime = mime_type if mime_type.startswith("video/") or mime_type.startswith("audio/") else "video/mp4"
        now = time.time()
        ticket = secrets.token_urlsafe(24)
        with _DRIVE_TICKET_LOCK:
            expired = [k for k, v in _DRIVE_TICKETS.items() if v["expires_at"] <= now]
            for k in expired:
                _DRIVE_TICKETS.pop(k, None)
            while len(_DRIVE_TICKETS) >= _DRIVE_TICKET_MAX:
                oldest = min(_DRIVE_TICKETS, key=lambda k: _DRIVE_TICKETS[k]["expires_at"])
                _DRIVE_TICKETS.pop(oldest, None)
            _DRIVE_TICKETS[ticket] = {
                "file_id": file_id,
                "access_token": tok,
                "mime_type": safe_mime,
                "name": name,
                "expires_at": now + _DRIVE_TICKET_TTL,
                "is_host_room": True,
            }
        resp_payload = {
            "ticket": ticket,
            "stream_path": f"/api/drive/stream/{ticket}",
            "file_id": file_id,
            "name": name,
            "mime_type": safe_mime,
        }
        if GOOGLE_DRIVE_API_KEY and _ensure_drive_anyone_reader(tok, file_id):
            resp_payload["direct_url"] = (
                f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}"
                f"?alt=media&acknowledgeAbuse=true&key={quote(GOOGLE_DRIVE_API_KEY)}"
            )
        return jsonify(resp_payload)
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/delete-file")
def rooms_delete_file():
    """Delete a watched video from Host Google Drive inside a verified Room folder."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    file_id = str(data.get("fileId") or "").strip()
    if not _DRIVE_FILE_ID.fullmatch(file_id):
        return jsonify({"error": "Invalid Drive file ID."}), 400

    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)
        f_resp = requests.get(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
            params={"fields": "id,parents,trashed"},
            headers={"Authorization": f"Bearer {tok}"},
            timeout=(5, 12),
        )
        if f_resp.status_code == 404:
            return jsonify({"ok": True})
        if not f_resp.ok:
            return jsonify({"error": f"Could not verify file ownership (HTTP {f_resp.status_code})."}), 502
        f_meta = f_resp.json()
        if folder_id not in (f_meta.get("parents") or []):
            return jsonify({"error": "This file does not belong to this Room."}), 403

        del_resp = requests.delete(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
            headers={"Authorization": f"Bearer {tok}"},
            timeout=(5, 12),
        )
        if del_resp.status_code not in (200, 204, 404):
            return jsonify({"error": f"Google Drive delete failed (HTTP {del_resp.status_code})."}), 502
        return jsonify({"ok": True})
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


def _get_drive_user_email(token_val):
    """Fetch authenticated Google Drive user's lowercase email address, or empty string."""
    try:
        r = requests.get(
            "https://www.googleapis.com/drive/v3/about",
            params={"fields": "user(emailAddress)"},
            headers={"Authorization": f"Bearer {token_val}"},
            timeout=(4, 8),
        )
        if r.ok:
            return ((r.json().get("user") or {}).get("emailAddress") or "").strip().lower()
    except Exception:
        pass
    return ""


@app.post("/api/rooms/import-from-drive")
def rooms_import_from_drive():
    """Instant move (same Google account) or server-side copy (cross-account) from Personal Drive to a Room."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    file_id = str(data.get("fileId") or "").strip()
    source_token = str(data.get("sourceAccessToken") or "").strip()
    remove_original = bool(data.get("removeOriginal", True))
    uploader_name = str(data.get("uploaderName") or "Room Member").strip()[:60] or "Room Member"

    if not _DRIVE_FILE_ID.fullmatch(file_id):
        return jsonify({"error": "Invalid Drive file ID."}), 400
    if not source_token:
        return jsonify({"error": "Personal Google Drive sign-in is required."}), 401

    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)

        host_email = _get_drive_user_email(tok)
        source_email = _get_drive_user_email(source_token)
        same_account = bool(host_email and source_email and host_email == source_email)

        app_props = {"roomCode": room_code, "uploadedBy": uploader_name}
        file_fields = "id,name,size,mimeType,createdTime,videoMediaMetadata,parents,trashed"

        if same_account and remove_original:
            for try_tok in (tok, source_token):
                meta_resp = requests.get(
                    f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
                    params={"fields": file_fields},
                    headers={"Authorization": f"Bearer {try_tok}"},
                    timeout=(5, 12),
                )
                if not meta_resp.ok:
                    continue
                meta = meta_resp.json()
                if meta.get("trashed"):
                    return jsonify({"error": "This file is in Trash in Google Drive."}), 404
                parents = meta.get("parents") or []
                if folder_id in parents:
                    return jsonify({
                        "ok": True,
                        "mode": "moved",
                        "file": meta,
                        "sourceFileId": file_id,
                        "removedOriginal": False,
                    })
                patch_params = {"addParents": folder_id, "fields": file_fields}
                other_parents = [p for p in parents if p != folder_id]
                if other_parents:
                    patch_params["removeParents"] = ",".join(other_parents)
                patch_resp = requests.patch(
                    f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
                    params=patch_params,
                    headers={"Authorization": f"Bearer {try_tok}", "Content-Type": "application/json"},
                    json={"appProperties": app_props},
                    timeout=(6, 15),
                )
                if patch_resp.ok:
                    return jsonify({
                        "ok": True,
                        "mode": "moved",
                        "file": patch_resp.json(),
                        "sourceFileId": file_id,
                        "removedOriginal": False,
                    })

        src_resp = requests.get(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
            params={"fields": "id,name,size,mimeType,createdTime,videoMediaMetadata,trashed"},
            headers={"Authorization": f"Bearer {source_token}"},
            timeout=(5, 12),
        )
        if src_resp.status_code == 404:
            return jsonify({"error": "Video file was not found in your Personal Google Drive."}), 404
        if not src_resp.ok:
            return jsonify({"error": f"Could not access Personal Drive video (HTTP {src_resp.status_code})."}), 403
        src_meta = src_resp.json()
        if src_meta.get("trashed"):
            return jsonify({"error": "This video is in Trash in your Personal Drive."}), 404

        if not same_account and host_email:
            perm_resp = requests.post(
                f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/permissions",
                params={"sendNotificationEmail": "false"},
                headers={"Authorization": f"Bearer {source_token}", "Content-Type": "application/json"},
                json={"role": "reader", "type": "user", "emailAddress": host_email},
                timeout=(5, 12),
            )
            if not perm_resp.ok and perm_resp.status_code not in (400, 409):
                return jsonify({"error": f"Could not share video permission with Host Drive (HTTP {perm_resp.status_code})."}), 502

        copy_resp = requests.post(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/copy",
            params={"fields": "id,name,size,mimeType,createdTime,videoMediaMetadata"},
            headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"},
            json={
                "name": src_meta.get("name") or "video.mp4",
                "parents": [folder_id],
                "description": f"Shifted to Clearplay Room {room_code} by {uploader_name}",
                "appProperties": app_props,
            },
            timeout=(8, 60),
        )
        if not copy_resp.ok:
            return jsonify({"error": f"Google Drive server copy failed (HTTP {copy_resp.status_code}): {copy_resp.text[:160]}"}), 502

        copied_file = copy_resp.json()
        removed_original = False
        if remove_original and copied_file.get("id") and copied_file.get("id") != file_id:
            del_src = requests.delete(
                f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
                headers={"Authorization": f"Bearer {source_token}"},
                timeout=(5, 12),
            )
            if del_src.status_code in (200, 204, 404):
                removed_original = True

        return jsonify({
            "ok": True,
            "mode": "copied",
            "file": copied_file,
            "sourceFileId": file_id,
            "removedOriginal": removed_original,
        })
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


@app.post("/api/rooms/export-to-drive")
def rooms_export_to_drive():
    """Save a copy or instant-move a Room video into the signed-in user's Personal Google Drive."""
    data = request.get_json(silent=True) or {}
    room_code = str(data.get("roomCode") or "").strip().upper()
    folder_id = str(data.get("driveFolderId") or "").strip()
    pin_hash = str(data.get("pinHash") or "").strip().lower()
    file_id = str(data.get("fileId") or "").strip()
    target_token = str(data.get("targetAccessToken") or "").strip()
    target_folder_id = str(data.get("targetFolderId") or "").strip()
    remove_from_room = bool(data.get("removeFromRoom", False))

    if not _DRIVE_FILE_ID.fullmatch(file_id):
        return jsonify({"error": "Invalid Drive file ID."}), 400
    if not target_token:
        return jsonify({"error": "Personal Google Drive sign-in is required."}), 401

    try:
        tok = _get_host_drive_access_token()
        _verify_room_folder(tok, folder_id, room_code, pin_hash)

        file_fields = "id,name,size,mimeType,createdTime,videoMediaMetadata,parents,trashed"
        src_resp = requests.get(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
            params={"fields": file_fields},
            headers={"Authorization": f"Bearer {tok}"},
            timeout=(5, 12),
        )
        if src_resp.status_code == 404:
            return jsonify({"error": "Video file was not found in this Room."}), 404
        if not src_resp.ok:
            return jsonify({"error": f"Could not access Room video (HTTP {src_resp.status_code})."}), 502
        src_meta = src_resp.json()
        if src_meta.get("trashed") or folder_id not in (src_meta.get("parents") or []):
            return jsonify({"error": "This video does not belong to this Room."}), 403

        if not _DRIVE_FILE_ID.fullmatch(target_folder_id):
            target_folder_id = _ensure_host_drive_folder(target_token, "Clearplay Uploads")

        host_email = _get_drive_user_email(tok)
        target_email = _get_drive_user_email(target_token)
        same_account = bool(host_email and target_email and host_email == target_email)

        if same_account and remove_from_room:
            parents = src_meta.get("parents") or []
            patch_params = {"addParents": target_folder_id, "fields": file_fields}
            other_parents = [p for p in parents if p != target_folder_id]
            if other_parents:
                patch_params["removeParents"] = ",".join(other_parents)
            for try_tok in (tok, target_token):
                patch_resp = requests.patch(
                    f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
                    params=patch_params,
                    headers={"Authorization": f"Bearer {try_tok}", "Content-Type": "application/json"},
                    json={"appProperties": {"roomCode": "", "uploadedBy": ""}},
                    timeout=(6, 15),
                )
                if patch_resp.ok:
                    return jsonify({
                        "ok": True,
                        "mode": "moved",
                        "file": patch_resp.json(),
                        "sourceFileId": file_id,
                        "removedFromRoom": True,
                    })

        if not same_account and target_email:
            perm_resp = requests.post(
                f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/permissions",
                params={"sendNotificationEmail": "false"},
                headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"},
                json={"role": "reader", "type": "user", "emailAddress": target_email},
                timeout=(5, 12),
            )
            if not perm_resp.ok and perm_resp.status_code not in (400, 409):
                return jsonify({"error": f"Could not share Room video with your Google Drive (HTTP {perm_resp.status_code})."}), 502

        copy_resp = requests.post(
            f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}/copy",
            params={"fields": "id,name,size,mimeType,createdTime,videoMediaMetadata"},
            headers={"Authorization": f"Bearer {target_token}", "Content-Type": "application/json"},
            json={
                "name": src_meta.get("name") or "video.mp4",
                "parents": [target_folder_id],
                "description": f"Saved from Clearplay Room {room_code} (Original Quality)",
            },
            timeout=(8, 60),
        )
        if not copy_resp.ok:
            return jsonify({"error": f"Google Drive server copy failed (HTTP {copy_resp.status_code}): {copy_resp.text[:160]}"}), 502

        copied_file = copy_resp.json()
        removed_from_room = False
        if remove_from_room and copied_file.get("id") and copied_file.get("id") != file_id:
            del_room = requests.delete(
                f"https://www.googleapis.com/drive/v3/files/{quote(file_id)}",
                headers={"Authorization": f"Bearer {tok}"},
                timeout=(5, 12),
            )
            if del_room.status_code in (200, 204, 404):
                removed_from_room = True

        return jsonify({
            "ok": True,
            "mode": "copied",
            "file": copied_file,
            "sourceFileId": file_id,
            "removedFromRoom": removed_from_room,
        })
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502


# ==================== REMOTE URL UPLOAD (CLOUD-TO-DRIVE) ====================

_REMOTE_UPLOAD_JOBS = {}
_REMOTE_UPLOAD_LOCK = threading.Lock()
_REMOTE_UPLOAD_CHUNK_BYTES = 16 * 1024 * 1024  # 16 MiB (exact multiple of 256 KiB for Drive Resumable API)
_REMOTE_JOB_TTL = 3600
_REMOTE_MAX_ACTIVE = 6

_EXT_TO_MIME = {
    "mp4": "video/mp4",
    "m4v": "video/mp4",
    "mkv": "video/x-matroska",
    "webm": "video/webm",
    "mov": "video/quicktime",
    "avi": "video/x-msvideo",
    "ts": "video/mp2t",
    "m4a": "audio/mp4",
    "mp3": "audio/mpeg",
}
_MIME_TO_EXT = {
    "video/mp4": "mp4",
    "video/x-m4v": "m4v",
    "video/x-matroska": "mkv",
    "video/webm": "webm",
    "video/quicktime": "mov",
    "video/x-msvideo": "avi",
    "video/mp2t": "ts",
    "audio/mp4": "m4a",
    "audio/mpeg": "mp3",
}


def _is_safe_public_url(raw_url):
    """Ensure URL is HTTP/HTTPS and resolves strictly to public IP addresses (anti-SSRF)."""
    val = str(raw_url or "").strip()
    if not val or len(val) > 4096:
        return False
    try:
        parsed = urlparse(val)
        if parsed.scheme not in ("http", "https"):
            return False
        host = (parsed.hostname or "").strip()
        if not host:
            return False
        infos = socket.getaddrinfo(host, None)
        if not infos:
            return False
        for info in infos:
            addr = info[4][0].split("%")[0]
            ip = ipaddress.ip_address(addr)
            if (
                ip.is_private
                or ip.is_loopback
                or ip.is_link_local
                or ip.is_multicast
                or ip.is_reserved
                or ip.is_unspecified
            ):
                return False
        return True
    except Exception:
        return False


def _open_safe_stream(url, headers, timeout=(10, 30), max_redirects=6):
    """Open an HTTP stream while validating every redirect target against SSRF."""
    cur_url = url
    for _ in range(max_redirects + 1):
        if not _is_safe_public_url(cur_url):
            raise ValueError("Blocked unsafe or private network URL.")
        resp = requests.get(
            cur_url,
            headers=headers,
            stream=True,
            allow_redirects=False,
            timeout=timeout,
        )
        if resp.status_code in (301, 302, 303, 307, 308):
            loc = resp.headers.get("Location") or ""
            resp.close()
            if not loc:
                raise RuntimeError(f"Redirect without Location (HTTP {resp.status_code}).")
            cur_url = urljoin(cur_url, loc)
            continue
        return resp, cur_url
    raise RuntimeError("Too many redirects while fetching remote video URL.")


def _sanitize_remote_filename(name, default_ext="mp4"):
    cleaned = re.sub(r'[\\/:*?"<>|\r\n]+', " ", str(name or "")).strip()
    cleaned = " ".join(cleaned.split())[:170]
    if not cleaned:
        cleaned = f"remote_video_{int(time.time())}"
    if not re.search(r"\.(mp4|mkv|webm|mov|m4v|avi|ts|m4a|mp3)$", cleaned, re.I):
        cleaned = f"{cleaned}.{default_ext}"
    return cleaned[:180]


def _infer_remote_media_names(custom_title, resp, final_url, fallback_ext="mp4"):
    ctype = (resp.headers.get("Content-Type") or "").split(";")[0].strip().lower()
    ext_from_ctype = _MIME_TO_EXT.get(ctype, "")

    cd = resp.headers.get("Content-Disposition") or ""
    cd_name = ""
    m_star = re.search(r"filename\*\s*=\s*(?:UTF-8''|utf-8'')?([^;\r\n]+)", cd)
    if m_star:
        cd_name = unquote(m_star.group(1).strip().strip('"'))
    else:
        m_plain = re.search(r'filename\s*=\s*"([^"]+)"|filename\s*=\s*([^;\r\n]+)', cd)
        if m_plain:
            cd_name = (m_plain.group(1) or m_plain.group(2) or "").strip()

    url_base = unquote(os.path.basename(urlparse(final_url).path or "")).strip()
    candidate = custom_title.strip() if custom_title and custom_title.strip() else (cd_name or url_base or f"Remote Video {int(time.time())}")

    ext_match = re.search(r"\.([A-Za-z0-9]{2,5})$", candidate)
    ext = ext_match.group(1).lower() if ext_match else (ext_from_ctype or fallback_ext)
    if ext not in _EXT_TO_MIME:
        ext = ext_from_ctype or fallback_ext

    file_name = _sanitize_remote_filename(candidate, default_ext=ext)
    title = re.sub(r"\.[^.]+$", "", file_name) or file_name
    mime_type = _EXT_TO_MIME.get(ext, ctype if ctype.startswith(("video/", "audio/")) else "video/mp4")
    return title[:200], file_name[:260], mime_type


def _init_drive_resumable_session(token, folder_id, file_name, mime_type, description="", app_props=None):
    headers = {
        "Authorization": f"Bearer {token}",
        "Content-Type": "application/json; charset=UTF-8",
        "X-Upload-Content-Type": mime_type,
    }
    body = {
        "name": file_name,
        "parents": [folder_id],
        "description": description or "Remote URL upload via Clearplay Studio",
    }
    if app_props:
        body["appProperties"] = app_props

    resp = requests.post(
        "https://www.googleapis.com/upload/drive/v3/files",
        params={
            "uploadType": "resumable",
            "fields": "id,name,size,mimeType,createdTime,videoMediaMetadata",
        },
        headers=headers,
        json=body,
        timeout=(8, 20),
    )
    if not resp.ok:
        raise RuntimeError(f"Google Drive upload init failed (HTTP {resp.status_code}): {resp.text[:180]}")
    session_url = resp.headers.get("Location") or ""
    if not session_url:
        raise RuntimeError("Google Drive did not return a resumable upload session URL.")
    return session_url


def _update_remote_job(job_id, **fields):
    with _REMOTE_UPLOAD_LOCK:
        job = _REMOTE_UPLOAD_JOBS.get(job_id)
        if not job:
            return
        job.update(fields)
        job["updatedAt"] = time.time()


def _put_drive_chunk_with_retry(session_url, chunk_bytes, start, end, total_hdr, cancel_event):
    last_err = None
    sess = _get_drive_http_session()
    for attempt in range(3):
        if cancel_event.is_set():
            raise InterruptedError("Upload cancelled.")
        try:
            resp = sess.put(
                session_url,
                headers={
                    "Content-Length": str(len(chunk_bytes)),
                    "Content-Range": f"bytes {start}-{end - 1}/{total_hdr}",
                },
                data=chunk_bytes,
                timeout=(10, 120),
            )
            if resp.status_code in (200, 201):
                return "done", (resp.json() if resp.text else {})
            if resp.status_code == 308:
                return "continue", None
            if resp.status_code in (404, 410):
                raise RuntimeError("Google Drive upload session expired.")
            if resp.status_code >= 500 or resp.status_code == 429:
                last_err = RuntimeError(f"Google Drive temporary error (HTTP {resp.status_code}).")
            else:
                raise RuntimeError(f"Google Drive rejected upload chunk (HTTP {resp.status_code}): {resp.text[:160]}")
        except (requests.RequestException, ValueError) as err:
            last_err = err
        if attempt < 2:
            if cancel_event.wait(1.5 * (attempt + 1)):
                raise InterruptedError("Upload cancelled.")
    raise last_err or RuntimeError("Google Drive upload chunk failed.")


def _stream_chunks_to_drive(job_id, byte_iter, session_url, known_total, cancel_event):
    """Buffer byte_iter into 256 KiB-aligned chunks and pipeline reads/uploads to Google Drive."""
    offset = 0
    started_at = time.time()
    uploaded_file = None

    def _emit_progress(sent):
        elapsed = max(0.001, time.time() - started_at)
        bps = sent / elapsed if elapsed >= 0.4 else 0.0
        eta = None
        if known_total and known_total > sent and bps > 1024:
            eta = max(0, int((known_total - sent) / bps))
        pct = None
        if known_total and known_total > 0:
            pct = min(99.9, round((sent / known_total) * 100, 1))
        _update_remote_job(
            job_id,
            phase="uploading",
            uploadedBytes=sent,
            totalBytes=known_total,
            percent=pct,
            speedBps=round(bps),
            etaSeconds=eta,
        )

    chunk_q = queue.Queue(maxsize=1)
    stop_event = threading.Event()
    prod_err = [None]
    _sentinel = object()

    def _producer():
        buf = bytearray()
        produced_any = False
        try:
            for piece in byte_iter:
                if cancel_event.is_set() or stop_event.is_set():
                    return
                if not piece:
                    continue
                buf.extend(piece)
                while len(buf) > _REMOTE_UPLOAD_CHUNK_BYTES:
                    if cancel_event.is_set() or stop_event.is_set():
                        return
                    chunk = bytes(buf[:_REMOTE_UPLOAD_CHUNK_BYTES])
                    del buf[:_REMOTE_UPLOAD_CHUNK_BYTES]
                    produced_any = True
                    while True:
                        if cancel_event.is_set() or stop_event.is_set():
                            return
                        try:
                            chunk_q.put((chunk, False), timeout=0.25)
                            break
                        except queue.Full:
                            continue
            if cancel_event.is_set() or stop_event.is_set():
                return
            if len(buf) > 0:
                final_chunk = bytes(buf)
                buf.clear()
                produced_any = True
                while True:
                    if cancel_event.is_set() or stop_event.is_set():
                        return
                    try:
                        chunk_q.put((final_chunk, True), timeout=0.25)
                        break
                    except queue.Full:
                        continue
            elif not produced_any:
                prod_err[0] = RuntimeError("Source stream returned 0 bytes.")
        except BaseException as err:
            prod_err[0] = err
        finally:
            while not stop_event.is_set() and not cancel_event.is_set():
                try:
                    chunk_q.put(_sentinel, timeout=0.25)
                    break
                except queue.Full:
                    continue

    prod_thread = threading.Thread(target=_producer, daemon=True)
    prod_thread.start()
    try:
        while True:
            if cancel_event.is_set():
                raise InterruptedError("Upload cancelled.")
            try:
                item = chunk_q.get(timeout=0.25)
            except queue.Empty:
                if not prod_thread.is_alive() and chunk_q.empty():
                    break
                continue
            if item is _sentinel:
                break
            chunk_bytes, is_final = item
            end = offset + len(chunk_bytes)
            total_hdr = str(end) if is_final else (str(known_total) if (known_total and known_total > end) else "*")
            status_flag, payload = _put_drive_chunk_with_retry(
                session_url,
                chunk_bytes,
                offset,
                end,
                total_hdr,
                cancel_event,
            )
            offset = end
            if not is_final:
                _emit_progress(offset)
            if is_final or status_flag == "done":
                uploaded_file = payload or {}
                if status_flag == "done" or is_final:
                    break
        if cancel_event.is_set():
            raise InterruptedError("Upload cancelled.")
        if prod_err[0] is not None:
            raise prod_err[0]
        if offset == 0 and uploaded_file is None:
            raise RuntimeError("Source stream returned 0 bytes.")
    finally:
        stop_event.set()
        prod_thread.join(timeout=2.0)

    _update_remote_job(
        job_id,
        uploadedBytes=offset,
        totalBytes=offset,
        percent=100.0,
        etaSeconds=0,
    )
    return uploaded_file or {}


def _pick_ytdlp_stream_plan(info, ffmpeg_exe):
    """Choose direct progressive stream or ffmpeg pipe plan from yt-dlp info."""
    formats = info.get("formats") or []
    direct_prog = []
    hls_prog = []
    adaptive_v = []
    adaptive_a = []

    for f in formats:
        url = f.get("url")
        if not url or not _is_safe_public_url(url):
            continue
        proto = str(f.get("protocol") or "").lower()
        vcodec = str(f.get("vcodec") or "none").lower()
        acodec = str(f.get("acodec") or "none").lower()
        ext = str(f.get("ext") or "").lower()
        height = _safe_int(f.get("height")) or 0
        tbr = float(f.get("tbr") or 0)
        size = _safe_int(f.get("filesize") or f.get("filesize_approx"))
        hdrs = dict(f.get("http_headers") or info.get("http_headers") or {})
        is_hls = "m3u8" in proto or ".m3u8" in urlparse(url).path.lower()

        if vcodec != "none" and acodec != "none":
            entry = {"url": url, "ext": ext or "mp4", "height": height, "tbr": tbr, "size": size, "headers": hdrs}
            if is_hls:
                hls_prog.append(entry)
            elif proto in ("http", "https", ""):
                direct_prog.append(entry)
        elif vcodec != "none" and acodec == "none":
            if proto in ("http", "https", "") or is_hls:
                adaptive_v.append({"url": url, "ext": ext, "vcodec": vcodec, "height": height, "tbr": tbr, "headers": hdrs, "is_hls": is_hls})
        elif vcodec == "none" and acodec != "none":
            if proto in ("http", "https", "") or is_hls:
                adaptive_a.append({"url": url, "ext": ext, "acodec": acodec, "tbr": tbr, "headers": hdrs, "is_hls": is_hls})

    if not direct_prog and not hls_prog and not (adaptive_v and adaptive_a):
        top_url = info.get("url")
        if top_url and _is_safe_public_url(top_url):
            top_proto = str(info.get("protocol") or "").lower()
            is_hls = "m3u8" in top_proto or ".m3u8" in urlparse(top_url).path.lower()
            entry = {
                "url": top_url,
                "ext": str(info.get("ext") or "mp4").lower(),
                "height": _safe_int(info.get("height")) or 0,
                "tbr": float(info.get("tbr") or 0),
                "size": _safe_int(info.get("filesize") or info.get("filesize_approx")),
                "headers": dict(info.get("http_headers") or {}),
            }
            if is_hls:
                hls_prog.append(entry)
            else:
                direct_prog.append(entry)

    direct_prog.sort(key=lambda x: (x["height"], 1 if x["ext"] == "mp4" else 0, x["tbr"]), reverse=True)
    hls_prog.sort(key=lambda x: (x["height"], x["tbr"]), reverse=True)
    adaptive_v.sort(key=lambda x: (x["height"], 1 if ("avc1" in x["vcodec"] or "h264" in x["vcodec"]) else 0, x["tbr"]), reverse=True)
    adaptive_a.sort(key=lambda x: (1 if ("mp4a" in x["acodec"] or "aac" in x["acodec"]) else 0, x["tbr"]), reverse=True)

    best_prog = direct_prog[0] if direct_prog else None
    best_adapt_h = adaptive_v[0]["height"] if (adaptive_v and adaptive_a) else 0

    if best_prog and (best_prog["height"] >= max(720, best_adapt_h) or not ffmpeg_exe):
        return {"kind": "direct", "stream": best_prog}

    if ffmpeg_exe and adaptive_v and adaptive_a:
        v = adaptive_v[0]
        # Match AAC audio when video is H.264/MP4 so we can remux cleanly into fragmented MP4
        is_h264 = "avc1" in v["vcodec"] or "h264" in v["vcodec"] or v["ext"] == "mp4"
        aac_aud = next((a for a in adaptive_a if "mp4a" in a["acodec"] or "aac" in a["acodec"] or a["ext"] in ("m4a", "mp4")), None)
        if is_h264 and aac_aud:
            return {"kind": "ffmpeg_mux", "video": v, "audio": aac_aud, "container": "mp4"}
        return {"kind": "ffmpeg_mux", "video": v, "audio": adaptive_a[0], "container": "mkv"}

    if ffmpeg_exe and hls_prog:
        return {"kind": "ffmpeg_hls", "stream": hls_prog[0], "container": "mp4"}

    if best_prog:
        return {"kind": "direct", "stream": best_prog}

    return None


def _build_ffmpeg_headers_arg(headers_dict):
    lines = []
    for k, v in (headers_dict or {}).items():
        lk = str(k or "").strip()
        lv = str(v or "").replace("\r", "").replace("\n", "").strip()
        if lk and lv and lk.lower() in ("user-agent", "referer", "origin", "cookie"):
            lines.append(f"{lk}: {lv}")
    return ("\r\n".join(lines) + "\r\n") if lines else ""


def _is_direct_media_response(resp, url):
    """Classify an HTTP response as direct downloadable media, HLS playlist, or HTML page."""
    ctype = (resp.headers.get("Content-Type") or "").split(";")[0].strip().lower()
    cd = (resp.headers.get("Content-Disposition") or "").lower()
    path_lower = urlparse(url).path.lower()

    is_hls = ctype in (
        "application/vnd.apple.mpegurl",
        "application/x-mpegurl",
        "audio/mpegurl",
    ) or path_lower.endswith(".m3u8")
    is_html = ("html" in ctype) or ctype == "application/xhtml+xml"
    is_text = is_html or ctype.startswith("text/") or "json" in ctype or "xml" in ctype or "javascript" in ctype
    has_media_ext = bool(re.search(r"\.(mp4|mkv|webm|mov|m4v|avi|ts|m4a|mp3)$", path_lower))
    has_attachment_media = ("attachment" in cd) and not is_text and not re.search(
        r"filename=[\"']?[^\"';]+\.(?:html?|txt|json|xml|zip|rar|7z|apk|exe)\b", cd
    )
    download_ctypes = (
        "application/octet-stream",
        "binary/octet-stream",
        "application/force-download",
        "application/x-download",
        "application/download",
        "application/unknown",
        "application/x-unknown",
    )
    is_direct = (
        not is_hls
        and not is_text
        and (
            ctype.startswith(("video/", "audio/"))
            or ctype in download_ctypes
            or has_media_ext
            or has_attachment_media
        )
    )
    return is_direct, is_hls, is_html


def _read_html_snippet(resp, max_bytes=524288):
    """Safely read up to max_bytes of an HTML response and close the stream."""
    chunks = []
    total = 0
    try:
        for piece in resp.iter_content(chunk_size=32768):
            if not piece:
                continue
            chunks.append(piece)
            total += len(piece)
            if total >= max_bytes:
                break
        return b"".join(chunks)[:max_bytes].decode("utf-8", "ignore")
    except Exception:
        return ""
    finally:
        try:
            resp.close()
        except Exception:
            pass


def _is_cloudflare_challenge(status_code, headers, snippet=""):
    if str((headers or {}).get("cf-mitigated") or "").lower() == "challenge":
        return True
    if status_code in (403, 429, 503):
        low = (snippet or "").lower()
        if "just a moment..." in low or "/cdn-cgi/challenge-platform/" in low or "_cf_chl_opt" in low:
            return True
    return False


def _extract_media_candidates_from_html(html_text, base_url, limit=8):
    """Extract likely video/stream/redirect URLs from an HTML page."""
    if not html_text:
        return []
    raw_hits = []
    patterns = [
        r'<meta[^>]+property=["\'](?:og:video(?::url|:secure_url)?|twitter:player:stream)["\'][^>]+content=["\']([^"\']+)["\']',
        r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\'](?:og:video(?::url|:secure_url)?|twitter:player:stream)["\']',
        r'<(?:video|source)\b[^>]+src=["\']([^"\']+)["\']',
        r'<meta[^>]+http-equiv=["\']refresh["\'][^>]+content=["\'][^"\']*url=([^"\'\s;>]+)',
        r'["\'](https?:\\?/\\?/[^"\'\s<>]+?\.(?:mp4|mkv|webm|mov|m4v|m3u8)(?:\?[^"\'\s<>]*)?)["\']',
        r'<a\b[^>]+download[^>]+href=["\']([^"\']+)["\']',
        r'<a\b[^>]+href=["\']([^"\']+\.(?:mp4|mkv|webm|mov|m4v|m3u8)(?:\?[^"\']*)?)["\']',
    ]
    for pat in patterns:
        for m in re.finditer(pat, html_text, re.I):
            val = html.unescape(m.group(1) or "").replace("\\/", "/").strip()
            if val:
                raw_hits.append(val)

    candidates = []
    seen = set()
    for raw in raw_hits:
        if raw.startswith(("data:", "blob:", "javascript:", "#")):
            continue
        abs_url = urljoin(base_url, raw)
        if abs_url in seen:
            continue
        if _is_safe_public_url(abs_url):
            seen.add(abs_url)
            candidates.append(abs_url)
        if len(candidates) >= limit:
            break
    return candidates


def _run_remote_upload_job(job_id, params):
    cancel_event = params["cancel_event"]
    source_url = params["url"]
    custom_title = params["title"]
    referer = params["referer"]
    cookie_hdr = params.get("cookie") or ""
    drive_token = params["drive_token"]
    folder_id = params["folder_id"]
    mode = params["mode"]
    room_code = params.get("room_code") or ""
    uploader_name = params.get("uploader_name") or "Room Member"

    req_headers = {
        "User-Agent": YT_WEB_HEADERS["User-Agent"],
        "Accept": "*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Accept-Encoding": "identity",
    }
    if referer:
        req_headers["Referer"] = referer
    if cookie_hdr:
        req_headers["Cookie"] = cookie_hdr

    description = (
        f"Remote URL upload to Clearplay Room {room_code} by {uploader_name}"
        if mode == "room"
        else "Remote URL upload via Clearplay Studio (Original Quality)"
    )
    app_props = {"roomCode": room_code, "uploadedBy": uploader_name[:60]} if mode == "room" else None

    resp = None
    proc = None
    session_url = ""

    def _cleanup_aborted_session():
        if session_url:
            try:
                requests.delete(session_url, timeout=(4, 8))
            except Exception:
                pass

    try:
        _update_remote_job(job_id, status="running", phase="probing", message="Inspecting video link…")

        # 1. Try direct media probe first
        final_url = source_url
        is_hls = False
        direct_ok = False
        html_snippet = ""
        http_err_code = None
        cf_blocked = False
        try:
            resp, final_url = _open_safe_stream(source_url, req_headers, timeout=(12, 30))
            if resp.ok:
                direct_ok, is_hls, is_html = _is_direct_media_response(resp, final_url)
                if not direct_ok and not is_hls and is_html:
                    html_snippet = _read_html_snippet(resp)
                    resp = None
            else:
                http_err_code = resp.status_code
                snippet = _read_html_snippet(resp, max_bytes=65536) if "html" in (resp.headers.get("Content-Type") or "").lower() else ""
                cf_blocked = _is_cloudflare_challenge(http_err_code, resp.headers, snippet)
                try:
                    resp.close()
                except Exception:
                    pass
                resp = None
        except ValueError:
            raise
        except Exception:
            if resp is not None:
                try:
                    resp.close()
                except Exception:
                    pass
                resp = None

        if cancel_event.is_set():
            raise InterruptedError("Upload cancelled.")

        if direct_ok and resp is not None:
            title, file_name, mime_type = _infer_remote_media_names(custom_title, resp, final_url)
            known_total = _safe_int(resp.headers.get("Content-Length")) if not resp.headers.get("Content-Encoding") else None
            _update_remote_job(
                job_id,
                phase="initializing",
                title=title,
                fileName=file_name,
                totalBytes=known_total,
                message=f"Starting direct transfer for {file_name}…",
            )
            session_url = _init_drive_resumable_session(
                drive_token, folder_id, file_name, mime_type,
                description=description, app_props=app_props,
            )
            drive_token = ""  # Drop OAuth token once session URL is minted
            _update_remote_job(job_id, phase="uploading", message="Transferring directly to Google Drive…")
            uploaded_file = _stream_chunks_to_drive(
                job_id,
                resp.iter_content(chunk_size=1048576),
                session_url,
                known_total,
                cancel_event,
            )
            meta = {"title": title, "duration": None, "width": None, "height": None, "thumbnail": ""}
        else:
            if resp is not None:
                try:
                    resp.close()
                except Exception:
                    pass
                resp = None

            _update_remote_job(job_id, phase="extracting", message="Extracting video stream from webpage…")
            ydl_opts = {
                "quiet": True,
                "no_warnings": True,
                "skip_download": True,
                "noplaylist": True,
                "socket_timeout": 15,
                "retries": 1,
                "http_headers": req_headers,
            }
            info = None
            ydl_err = None
            if not is_hls and not cf_blocked:
                try:
                    with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                        info = ydl.extract_info(source_url, download=False)
                except Exception as err:
                    ydl_err = err

            if not info and is_hls:
                info = {
                    "title": custom_title or "Remote Stream",
                    "url": final_url,
                    "protocol": "m3u8_native",
                    "ext": "mp4",
                    "http_headers": req_headers,
                }

            # Fallback: inspect HTML page for <video>/<source>/og:video/direct media links
            if not info and html_snippet:
                candidates = _extract_media_candidates_from_html(html_snippet, final_url)
                cand_headers = {**req_headers, "Referer": referer or final_url}
                for cand_url in candidates:
                    if cancel_event.is_set():
                        raise InterruptedError("Upload cancelled.")
                    c_resp = None
                    try:
                        c_resp, c_final = _open_safe_stream(cand_url, cand_headers, timeout=(10, 25))
                        if c_resp.ok:
                            c_direct, c_hls, _ = _is_direct_media_response(c_resp, c_final)
                            if c_direct:
                                title, file_name, mime_type = _infer_remote_media_names(custom_title, c_resp, c_final)
                                known_total = _safe_int(c_resp.headers.get("Content-Length")) if not c_resp.headers.get("Content-Encoding") else None
                                _update_remote_job(
                                    job_id,
                                    phase="initializing",
                                    title=title,
                                    fileName=file_name,
                                    totalBytes=known_total,
                                    message=f"Found video stream — starting transfer for {file_name}…",
                                )
                                session_url = _init_drive_resumable_session(
                                    drive_token, folder_id, file_name, mime_type,
                                    description=description, app_props=app_props,
                                )
                                drive_token = ""
                                _update_remote_job(job_id, phase="uploading", message="Transferring directly to Google Drive…")
                                resp = c_resp
                                uploaded_file = _stream_chunks_to_drive(
                                    job_id,
                                    c_resp.iter_content(chunk_size=1048576),
                                    session_url,
                                    known_total,
                                    cancel_event,
                                )
                                meta = {"title": title, "duration": None, "width": None, "height": None, "thumbnail": ""}
                                info = {"_already_uploaded": True}
                                break
                            if c_hls:
                                c_resp.close()
                                info = {
                                    "title": custom_title or "Remote Stream",
                                    "url": c_final,
                                    "protocol": "m3u8_native",
                                    "ext": "mp4",
                                    "http_headers": cand_headers,
                                }
                                break
                        c_resp.close()
                    except Exception:
                        if c_resp is not None:
                            try:
                                c_resp.close()
                            except Exception:
                                pass

            if not info:
                if cf_blocked:
                    raise RuntimeError(
                        "This site uses Cloudflare anti-bot protection, which blocks cloud servers. "
                        "Tap Download once in Chrome, cancel it, then copy the direct download link from Chrome Downloads."
                    )
                if http_err_code == 403:
                    raise RuntimeError(
                        "Target website blocked server access (HTTP 403). Open Options ▾ to add the page Referer URL (or Cookie), or paste the direct CDN link from Chrome Downloads."
                    )
                if http_err_code in (401, 404, 410):
                    raise RuntimeError(f"Target link is inaccessible or expired (HTTP {http_err_code}).")
                if html_snippet:
                    raise RuntimeError(
                        "No direct video file was found on that webpage (it may use a countdown or JS download button). "
                        "Tap Download once in Chrome, cancel it, and paste the direct file URL from Chrome Downloads."
                    )
                detail = str(ydl_err or "No playable video stream found on this URL.")
                raise RuntimeError(f"Could not extract video: {detail[:180]}")

            if info.get("_already_uploaded"):
                plan = None
            else:
                ffmpeg_exe = _get_ffmpeg_exe()
                plan = _pick_ytdlp_stream_plan(info, ffmpeg_exe)
                if not plan:
                    raise RuntimeError("No compatible downloadable video stream found on this URL.")

            if plan:
                raw_title = (custom_title or info.get("title") or f"Remote Video {int(time.time())}").strip()
                meta = {
                    "title": raw_title[:200],
                    "duration": _safe_int(info.get("duration")),
                    "width": _safe_int(info.get("width")),
                    "height": _safe_int(info.get("height")),
                    "thumbnail": str(info.get("thumbnail") or "")[:150000],
                }

            if plan and plan["kind"] == "direct":
                stream = plan["stream"]
                s_headers = {**req_headers, **(stream.get("headers") or {})}
                resp, stream_final_url = _open_safe_stream(stream["url"], s_headers, timeout=(10, 30))
                if not resp.ok:
                    code = resp.status_code
                    resp.close()
                    raise RuntimeError(f"Upstream video host returned HTTP {code}.")
                title, file_name, mime_type = _infer_remote_media_names(
                    raw_title, resp, stream_final_url, fallback_ext=stream.get("ext") or "mp4"
                )
                known_total = stream.get("size") or (_safe_int(resp.headers.get("Content-Length")) if not resp.headers.get("Content-Encoding") else None)
                meta["title"] = title
                if not meta["height"] and stream.get("height"):
                    meta["height"] = stream["height"]

                _update_remote_job(
                    job_id,
                    phase="initializing",
                    title=title,
                    fileName=file_name,
                    totalBytes=known_total,
                    message=f"Starting stream transfer for {file_name}…",
                )
                session_url = _init_drive_resumable_session(
                    drive_token, folder_id, file_name, mime_type,
                    description=description, app_props=app_props,
                )
                drive_token = ""
                _update_remote_job(job_id, phase="uploading", message="Transferring directly to Google Drive…")
                uploaded_file = _stream_chunks_to_drive(
                    job_id,
                    resp.iter_content(chunk_size=1048576),
                    session_url,
                    known_total,
                    cancel_event,
                )
            elif plan:
                container = plan["container"]
                ext = "mkv" if container == "mkv" else "mp4"
                mime_type = _EXT_TO_MIME[ext]
                file_name = _sanitize_remote_filename(raw_title, default_ext=ext)
                title = re.sub(r"\.[^.]+$", "", file_name) or file_name
                meta["title"] = title

                cmd = [ffmpeg_exe, "-loglevel", "error"]
                if plan["kind"] == "ffmpeg_mux":
                    v = plan["video"]
                    a = plan["audio"]
                    if not meta["height"] and v.get("height"):
                        meta["height"] = v["height"]
                    vh_arg = _build_ffmpeg_headers_arg({**req_headers, **(v.get("headers") or {})})
                    ah_arg = _build_ffmpeg_headers_arg({**req_headers, **(a.get("headers") or {})})
                    if vh_arg:
                        cmd.extend(["-headers", vh_arg])
                    cmd.extend(["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "4", "-i", v["url"]])
                    if ah_arg:
                        cmd.extend(["-headers", ah_arg])
                    cmd.extend(["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "4", "-i", a["url"]])
                    cmd.extend(["-map", "0:v:0", "-map", "1:a:0", "-c:v", "copy", "-c:a", "copy"])
                else:
                    st = plan["stream"]
                    if not meta["height"] and st.get("height"):
                        meta["height"] = st["height"]
                    sh_arg = _build_ffmpeg_headers_arg({**req_headers, **(st.get("headers") or {})})
                    if sh_arg:
                        cmd.extend(["-headers", sh_arg])
                    cmd.extend(["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "4", "-i", st["url"]])
                    cmd.extend(["-c", "copy"])
                    if container == "mp4":
                        cmd.extend(["-bsf:a", "aac_adtstoasc"])

                if container == "mp4":
                    cmd.extend(["-movflags", "frag_keyframe+empty_moov+default_base_moof", "-f", "mp4", "pipe:1"])
                else:
                    cmd.extend(["-f", "matroska", "pipe:1"])

                _update_remote_job(
                    job_id,
                    phase="initializing",
                    title=title,
                    fileName=file_name,
                    totalBytes=None,
                    message=f"Remuxing & streaming {file_name} to Google Drive…",
                )
                proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=1048576)
                first_chunk = proc.stdout.read(65536)
                if not first_chunk:
                    err_txt = ""
                    try:
                        err_txt = (proc.stderr.read() or b"").decode("utf-8", "ignore")[:240]
                    except Exception:
                        pass
                    raise RuntimeError(f"Could not read stream via ffmpeg: {err_txt or 'empty stream'}")

                session_url = _init_drive_resumable_session(
                    drive_token, folder_id, file_name, mime_type,
                    description=description, app_props=app_props,
                )
                drive_token = ""
                _update_remote_job(job_id, phase="uploading", message="Transferring stream directly to Google Drive…")

                def _proc_iter():
                    yield first_chunk
                    while True:
                        if cancel_event.is_set():
                            break
                        block = proc.stdout.read(1048576)
                        if not block:
                            try:
                                rc = proc.wait(timeout=5)
                            except Exception:
                                rc = None
                            if rc not in (0, None) and not cancel_event.is_set():
                                err_txt = ""
                                try:
                                    err_txt = (proc.stderr.read() or b"").decode("utf-8", "ignore")[:200]
                                except Exception:
                                    pass
                                raise RuntimeError(f"Stream interrupted (ffmpeg exit {rc}): {err_txt or 'upstream closed'}")
                            break
                        yield block

                uploaded_file = _stream_chunks_to_drive(job_id, _proc_iter(), session_url, None, cancel_event)

        if not uploaded_file.get("id"):
            raise RuntimeError("Upload completed without returning a Google Drive file ID.")

        _update_remote_job(
            job_id,
            status="done",
            phase="done",
            percent=100.0,
            message="Saved to Google Drive in original quality!",
            file=uploaded_file,
            meta=meta,
        )
    except InterruptedError:
        _cleanup_aborted_session()
        _update_remote_job(job_id, status="cancelled", phase="cancelled", message="Remote upload cancelled.")
    except Exception as err:
        _cleanup_aborted_session()
        _update_remote_job(job_id, status="error", phase="error", error=str(err), message=str(err))
    finally:
        if resp is not None:
            try:
                resp.close()
            except Exception:
                pass
        if proc is not None:
            for pipe in (proc.stdout, proc.stderr):
                try:
                    if pipe:
                        pipe.close()
                except Exception:
                    pass
            try:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=2)
            except Exception:
                pass


@app.post("/api/remote-upload/start")
def remote_upload_start():
    """Start a zero-disk background transfer from a remote URL directly to Google Drive."""
    data = request.get_json(silent=True) or {}
    mode = str(data.get("mode") or "personal").strip().lower()
    raw_url = str(data.get("url") or "").strip()
    custom_title = str(data.get("title") or "").strip()[:180]
    referer = str(data.get("referer") or "").replace("\r", "").replace("\n", "").strip()[:500]
    cookie_hdr = str(data.get("cookie") or "").replace("\r", "").replace("\n", "").strip()[:2000]

    if mode not in ("personal", "room"):
        return jsonify({"error": "Invalid upload mode."}), 400
    if not _is_safe_public_url(raw_url):
        return jsonify({"error": "Enter a valid public HTTP/HTTPS video URL."}), 400
    if referer and not _is_safe_public_url(referer):
        return jsonify({"error": "Invalid Referer URL."}), 400

    try:
        if mode == "room":
            room_code = str(data.get("roomCode") or "").strip().upper()
            folder_id = str(data.get("driveFolderId") or "").strip()
            pin_hash = str(data.get("pinHash") or "").strip().lower()
            uploader_name = str(data.get("uploaderName") or "Room Member").strip()[:60] or "Room Member"
            drive_token = _get_host_drive_access_token()
            _verify_room_folder(drive_token, folder_id, room_code, pin_hash)
        else:
            room_code = ""
            uploader_name = ""
            drive_token = str(data.get("accessToken") or "").strip()
            if len(drive_token) < 20 or len(drive_token) > 4096:
                return jsonify({"error": "Connect Google Drive first before remote downloading."}), 401
            folder_id = str(data.get("driveFolderId") or "").strip()
            if not _DRIVE_FILE_ID.fullmatch(folder_id):
                folder_id = _ensure_host_drive_folder(drive_token, "Clearplay Uploads")
    except PermissionError as err:
        return jsonify({"error": str(err)}), 403
    except Exception as err:
        return jsonify({"error": str(err)}), 502

    now = time.time()
    job_id = secrets.token_urlsafe(16)
    cancel_event = threading.Event()
    with _REMOTE_UPLOAD_LOCK:
        stale = [k for k, v in _REMOTE_UPLOAD_JOBS.items() if now - v.get("updatedAt", now) > _REMOTE_JOB_TTL]
        for k in stale:
            _REMOTE_UPLOAD_JOBS.pop(k, None)
        active_count = sum(1 for v in _REMOTE_UPLOAD_JOBS.values() if v.get("status") in ("queued", "running"))
        if active_count >= _REMOTE_MAX_ACTIVE:
            return jsonify({"error": "Server is busy with other remote transfers. Please wait a minute and retry."}), 429
        _REMOTE_UPLOAD_JOBS[job_id] = {
            "jobId": job_id,
            "mode": mode,
            "roomCode": room_code,
            "status": "queued",
            "phase": "probing",
            "title": custom_title or "Remote video",
            "fileName": "",
            "uploadedBytes": 0,
            "totalBytes": None,
            "percent": 0.0,
            "speedBps": 0,
            "etaSeconds": None,
            "message": "Queued for cloud transfer…",
            "error": "",
            "file": None,
            "meta": None,
            "createdAt": now,
            "updatedAt": now,
            "_cancel_event": cancel_event,
        }

    worker = threading.Thread(
        target=_run_remote_upload_job,
        args=(job_id, {
            "url": raw_url,
            "title": custom_title,
            "referer": referer,
            "cookie": cookie_hdr,
            "drive_token": drive_token,
            "folder_id": folder_id,
            "mode": mode,
            "room_code": room_code,
            "uploader_name": uploader_name,
            "cancel_event": cancel_event,
        }),
        daemon=True,
    )
    worker.start()
    return jsonify({"jobId": job_id}), 202


@app.get("/api/remote-upload/status/<job_id>")
def remote_upload_status(job_id):
    with _REMOTE_UPLOAD_LOCK:
        job = _REMOTE_UPLOAD_JOBS.get(job_id or "")
        if not job:
            return jsonify({"error": "Remote upload job not found or expired."}), 404
        payload = {k: v for k, v in job.items() if not k.startswith("_")}
    return jsonify(payload)


@app.post("/api/remote-upload/cancel/<job_id>")
def remote_upload_cancel(job_id):
    with _REMOTE_UPLOAD_LOCK:
        job = _REMOTE_UPLOAD_JOBS.get(job_id or "")
        if not job:
            return jsonify({"error": "Remote upload job not found."}), 404
        ev = job.get("_cancel_event")
        if ev:
            ev.set()
        if job.get("status") in ("queued", "running"):
            job["status"] = "cancelling"
            job["message"] = "Cancelling transfer…"
            job["updatedAt"] = time.time()
    return jsonify({"ok": True})


@app.get("/health")
def health():
    return jsonify({
        "ok": True,
        "audio_stream_proxy": True,
        "download_proxy": True,
        "drive_stream_proxy": True,
        "remote_upload": True,
        "ffmpeg": bool(_get_ffmpeg_exe()),
    })


if __name__ == "__main__":
    app.run(host=HOST, port=PORT, debug=False)
