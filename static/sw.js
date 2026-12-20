const CACHE_NAME = 'clearplay-shell-v51';
const SHELL_ASSETS = [
  '/',
  '/index.html',
  '/manifest.webmanifest',
  '/favicon.svg',
  '/icon-192.png',
  '/icon-512.png',
  '/apple-touch-icon.png'
];

const driveStreams = new Map();

self.addEventListener('message', event => {
  const msg = event.data;
  if (!msg || typeof msg !== 'object') return;
  if (msg.type === 'REGISTER_DRIVE_STREAM' && msg.fileId && msg.token) {
    driveStreams.set(String(msg.fileId), {
      token: String(msg.token),
      mimeType: String(msg.mimeType || 'video/mp4'),
      updatedAt: Date.now()
    });
  } else if (msg.type === 'CLEAR_DRIVE_STREAMS') {
    driveStreams.clear();
  }
});

self.addEventListener('install', event => {
  event.waitUntil(
    caches.open(CACHE_NAME)
      .then(cache => Promise.all(
        SHELL_ASSETS.map(asset => cache.add(new Request(asset, { cache: 'reload' })))
      ))
      .then(() => self.skipWaiting())
      .catch(() => self.skipWaiting())
  );
});

self.addEventListener('activate', event => {
  event.waitUntil(
    caches.keys()
      .then(keys => Promise.all(keys.filter(k => k !== CACHE_NAME).map(k => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', event => {
  const req = event.request;
  if (req.method !== 'GET' && req.method !== 'HEAD') return;

  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;

  // Authorized direct stream bridge for user's Google Drive videos (zero proxy hop)
  if (url.pathname.startsWith('/drive-stream/')) {
    const fileId = decodeURIComponent(url.pathname.slice('/drive-stream/'.length).split('/')[0] || '');
    const entry = driveStreams.get(fileId);
    if (!entry || !entry.token) {
      event.respondWith(new Response('Drive stream session unavailable', { status: 401 }));
      return;
    }
    const headers = new Headers();
    headers.set('Authorization', `Bearer ${entry.token}`);
    const rangeHdr = req.headers.get('Range');
    if (rangeHdr) headers.set('Range', rangeHdr);
    const driveUrl = `https://www.googleapis.com/drive/v3/files/${encodeURIComponent(fileId)}?alt=media&acknowledgeAbuse=true`;
    const fetchOpts = { method: req.method, headers, mode: 'cors' };
    if (req.signal) fetchOpts.signal = req.signal;
    event.respondWith(fetch(driveUrl, fetchOpts));
    return;
  }

  if (req.method !== 'GET') return;
  if (url.pathname.startsWith('/api/') || url.pathname.startsWith('/__/')) return;

  // Network-first with HTTP cache bypass on HTML/navigation so updates arrive immediately
  const isHtmlShell = req.mode === 'navigate' || url.pathname === '/' || url.pathname === '/index.html';
  const networkFetch = isHtmlShell
    ? fetch(url.href, { cache: 'no-store' })
    : fetch(req);

  event.respondWith(
    networkFetch
      .then(resp => {
        if (resp && resp.status === 200 && resp.type === 'basic') {
          const copy = resp.clone();
          caches.open(CACHE_NAME).then(cache => cache.put(req, copy)).catch(() => {});
        }
        return resp;
      })
      .catch(async () => {
        const cached = await caches.match(req);
        if (cached) return cached;
        if (req.mode === 'navigate') return caches.match('/index.html');
        return new Response('', { status: 504 });
      })
  );
});
