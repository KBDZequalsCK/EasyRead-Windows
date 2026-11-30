'use strict';

/**
 * WebDAV client and sync behaviour against a stateful fake server.
 * Run only this suite with: node tools/webdav-test.js
 */

const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const {
  WebDAVClient,
  normalizeServer,
  validateServer,
  assertNoDowngrade,
} = require('../electron/webdav-client');

// Loading the sync module must never touch the real library during tests.
const testAppData = fs.mkdtempSync(path.join(os.tmpdir(), 'easyread-webdav-merge-'));
process.env.APPDATA = testAppData;
const { library, webdav, supportDir } = require('../electron/store');
const webdavSync = require('../electron/webdav');
const syncTest = webdavSync._test;

let failures = 0;
let checks = 0;
function check(name, ok, detail) {
  checks++;
  if (ok) console.log('  ✓ ' + name);
  else {
    failures++;
    console.log('  ✗ ' + name + (detail ? '  → ' + detail : ''));
  }
}

const USER = 'reader@example.com';
const PASS = 'app-password';
const rawPassword = 'raw:' + Buffer.from(PASS).toString('base64');
const log = [];
const requests = [];
const sockets = new Set();
let collections = new Set();
let resources = new Map();
let base = '';
let redirectTargetUrl = '';
let redirectTargetRequests = 0;
let rootPath = '/dav/EasyRead';
let etagCounter = 0;
let resourceVersion = 0;
let jianguoyunMissing401 = true;
let manifestStatus = 0;
let propfindFailures = new Map();
let getFailures = new Map();
let putFailures = new Map();
let stallPaths = new Set();
let onRootPut = null;

function keyFor(relative) {
  return path.posix.join(rootPath, relative).replace(/\/+$/, '');
}

function multistatus(entries) {
  const blocks = entries.map((entry) => `<d:response>
<d:href>${entry.href}</d:href><d:propstat><d:prop>
<d:resourcetype>${entry.isCollection ? '<d:collection/>' : ''}</d:resourcetype>
<d:getcontentlength>${entry.size || 0}</d:getcontentlength>
<d:displayname>${entry.href.split('/').filter(Boolean).pop() || ''}</d:displayname>
</d:prop><d:status>HTTP/1.1 207 Multi-Status</d:status></d:propstat>
</d:response>`);
  return `<?xml version="1.0" encoding="utf-8"?><d:multistatus xmlns:d="DAV:">${blocks.join('')}</d:multistatus>`;
}

function setResource(pathKey, body) {
  const etag = `"etag-${++etagCounter}"`;
  resources.set(pathKey, { body: Buffer.isBuffer(body) ? body : Buffer.from(String(body)), etag });
  resourceVersion++;
  return etag;
}

function send(response, status, body, headers) {
  response.writeHead(status, headers || {});
  response.end(body || '');
}

async function handleRequest(request, response) {
  const url = new URL(request.url, 'http://127.0.0.1');
  const pathname = decodeURIComponent(url.pathname);
  const pathKey = pathname.replace(/\/+$/, '') || '/';
  log.push(request.method + ' ' + pathname);
  requests.push({ method: request.method, path: pathKey, headers: request.headers });

  const header = request.headers.authorization || '';
  const expected = 'Basic ' + Buffer.from(`${USER}:${PASS}`).toString('base64');
  if (header !== expected) {
    request.resume();
    send(response, 401, 'unauthorized', { 'WWW-Authenticate': 'Basic realm="fake"' });
    return;
  }

  if (pathKey === '/dav/EasyRead/redirect-same') {
    request.resume();
    send(response, 302, '', { Location: '/dav/redirect-target' });
    return;
  }
  if (pathKey === '/dav/redirect-target') {
    request.resume();
    send(response, 200, 'same-origin');
    return;
  }
  if (pathKey === '/dav/EasyRead/redirect-cross') {
    request.resume();
    send(response, 307, '', { Location: redirectTargetUrl + '/must-not-arrive' });
    return;
  }

  if (request.method === 'PROPFIND') {
    request.resume();
    const forced = propfindFailures.get(pathKey);
    if (forced) {
      send(response, forced, 'forced PROPFIND failure');
      return;
    }
    if (!collections.has(pathKey)) {
      send(response, jianguoyunMissing401 ? 401 : 404, 'not found');
      return;
    }
    const entries = [{ href: pathname, isCollection: true }];
    if (request.headers.depth === '1') {
      const prefix = pathKey === '/' ? '/' : pathKey + '/';
      for (const item of collections) {
        if (item !== pathKey && item.startsWith(prefix) && !item.slice(prefix.length).includes('/')) {
          entries.push({ href: item, isCollection: true });
        }
      }
      for (const [item, resource] of resources) {
        if (item.startsWith(prefix) && !item.slice(prefix.length).includes('/')) {
          entries.push({ href: item, isCollection: false, size: resource.body.length });
        }
      }
    }
    send(response, 207, multistatus(entries), { 'content-type': 'application/xml; charset=utf-8' });
    return;
  }

  if (request.method === 'MKCOL') {
    request.resume();
    if (collections.has(pathKey)) {
      send(response, 405);
      return;
    }
    const parent = pathKey.slice(0, pathKey.lastIndexOf('/')) || '/';
    if (!collections.has(parent)) {
      send(response, 409);
      return;
    }
    collections.add(pathKey);
    send(response, 201);
    return;
  }

  if (request.method === 'GET') {
    request.resume();
    if (pathKey === keyFor('manifest.json') && manifestStatus) {
      send(response, manifestStatus, 'forced manifest failure');
      return;
    }
    const forced = getFailures.get(pathKey);
    if (forced) {
      send(response, forced, 'forced GET failure');
      return;
    }
    const resource = resources.get(pathKey);
    if (!resource) {
      send(response, 404, 'not found');
      return;
    }
    if (stallPaths.has(pathKey)) {
      response.writeHead(200, { etag: resource.etag, 'content-type': 'application/octet-stream' });
      response.write(resource.body.subarray(0, Math.min(2, resource.body.length)));
      // Intentionally never finish. The client idle timer must abort the body.
      return;
    }
    send(response, 200, resource.body, { etag: resource.etag, 'content-type': 'application/octet-stream' });
    return;
  }

  if (request.method === 'PUT') {
    const chunks = [];
    for await (const chunk of request) chunks.push(chunk);
    const body = Buffer.concat(chunks);
    const forced = putFailures.get(pathKey);
    if (forced) {
      send(response, forced, 'forced PUT failure');
      return;
    }
    if (pathKey === keyFor('manifest.json') && onRootPut) {
      const handled = await onRootPut({ request, response, body, pathKey });
      if (handled) return;
    }
    const current = resources.get(pathKey);
    if (request.headers['if-match'] && (!current || request.headers['if-match'] !== current.etag)) {
      send(response, 412, 'etag mismatch');
      return;
    }
    if (request.headers['if-none-match'] === '*' && current) {
      send(response, 412, 'already exists');
      return;
    }
    const etag = setResource(pathKey, body);
    send(response, current ? 204 : 201, '', { etag });
    return;
  }

  request.resume();
  send(response, 405);
}

const server = http.createServer((request, response) => {
  handleRequest(request, response).catch((error) => {
    if (!response.headersSent) response.writeHead(500);
    response.end(String(error.stack || error));
  });
});
const redirectTarget = http.createServer((request, response) => {
  redirectTargetRequests++;
  request.resume();
  send(response, 200, 'cross-origin request was followed');
});
server.on('connection', (socket) => {
  sockets.add(socket);
  socket.on('close', () => sockets.delete(socket));
});

function clientFor(remoteLayout, password) {
  return new WebDAVClient({
    server: base,
    username: USER,
    password: password || PASS,
    remoteLayout,
    requestTimeout: 1000,
    idleTimeout: 100,
  });
}

function configureSync() {
  Object.assign(webdav.data.settings, {
    enabled: true,
    provider: 'custom',
    server: base,
    username: USER,
    password: rawPassword,
    remoteLayout: 'easyread',
    autoSync: true,
    requestTimeout: 1000,
    idleTimeout: 80,
    lastError: '',
  });
}

function resetCloud(options = {}) {
  rootPath = '/dav/EasyRead';
  collections = new Set([
    '/dav',
    rootPath,
    keyFor('objects'),
    keyFor('objects/books'),
    keyFor('snapshots'),
    keyFor('snapshots/base'),
  ]);
  resources = new Map();
  log.length = 0;
  requests.length = 0;
  manifestStatus = 0;
  propfindFailures = new Map();
  getFailures = new Map();
  putFailures = new Map();
  stallPaths = new Set();
  onRootPut = null;
  jianguoyunMissing401 = false;
  resourceVersion = 0;
  library.data.books = [];
  configureSync();
  if (options.seed !== false) seedSnapshot([]);
}

function seedSnapshot(files) {
  const dataPath = 'snapshots/base/readerzen.json';
  setResource(keyFor(dataPath), JSON.stringify({ app: 'readerZen', formatVersion: 1, createdAt: 1, files }));
  setResource(keyFor('manifest.json'), JSON.stringify({ app: 'readerZen', formatVersion: 3, dataPath, snapshots: [] }));
}

function remoteEntry(name, content, progress = 0, options = {}) {
  const buffer = Buffer.from(content);
  const digest = crypto.createHash('sha256').update(buffer).digest('hex');
  const objectID = options.objectID || crypto.randomUUID();
  const remoteName = options.legacyName ? `${objectID}.txt` : `${digest}.txt`;
  const remotePath = `objects/books/${remoteName}`;
  const extra = { webdav: { path: remotePath } };
  if (!options.noSha && !options.legacyName) extra.webdav.sha256 = digest;
  const entry = {
    objectID,
    displayName: name,
    author: '',
    fileType: 'txt',
    fileSize: String(buffer.length),
    progress: String(progress),
    updatedAt: options.updatedAt || 0,
    progressUpdatedAt: options.updatedAt || 0,
    deviceId: options.deviceId || '',
    readText: options.readText || '',
    isRemove: 0,
    extraJSON: JSON.stringify(extra),
  };
  setResource(keyFor(remotePath), buffer);
  return { entry, digest, remotePath, buffer };
}

function readRemoteJSON(relative) {
  const resource = resources.get(keyFor(relative));
  return resource ? JSON.parse(resource.body.toString('utf8')) : null;
}

function localBook(title, content, progress, updatedAt) {
  const filePath = path.join(testAppData, `${crypto.randomBytes(5).toString('hex')}.txt`);
  fs.writeFileSync(filePath, content);
  return {
    id: crypto.randomUUID(),
    path: filePath,
    title,
    author: '',
    format: 'TXT',
    progress,
    textProgress: progress,
    zenProgress: progress * 100,
    progressUpdatedAt: updatedAt || 0,
    source: 'folder',
  };
}

function testCloudRecordMatching() {
  const localPath = path.join(testAppData, 'duplicate.mobi');
  fs.writeFileSync(localPath, 'same-size');
  const size = fs.statSync(localPath).size;
  const cloud = {
    id: 'cloud', source: 'webdav', objectID: 'cloud-book-id',
    remotePath: 'objects/books/cloud-book-id.mobi', title: '心理罪套装', format: 'MOBI',
    path: path.join(testAppData, 'missing-cloud.mobi'), progress: 0, textProgress: 0, zenProgress: 47.5278,
  };
  const duplicate = {
    id: 'local', source: 'folder', objectID: '', title: '心理罪套装', format: 'MOBI', path: localPath,
    progress: 0, textProgress: 0, zenProgress: 0,
  };
  library.data.books = [cloud, duplicate];
  const entry = {
    objectID: 'cloud-book-id', fileType: 'mobi', displayName: '心理罪套装', fileSize: String(size),
    progress: '73.77028919119807',
    readText: '\r\n自序 命运光轮\r\n2',
  };
  check('cloud objectID wins over a local duplicate', syncTest.matchLocalBook(entry) === cloud);
  check('ambiguous title matches never auto-bind', syncTest.matchLocalBook(Object.assign({}, entry, { objectID: 'unknown-id' })) === null);
  library.data.books = [cloud];
  check('a unique legacy cloud title can still match', syncTest.matchLocalBook(Object.assign({}, entry, { objectID: 'unknown-id' })) === cloud);

  const advanced = syncTest.applyCloudPosition(cloud, Number(entry.progress), entry);
  check('advancing cloud progress is accepted', advanced === true);
  check('cloud restore fields advance together', cloud.zenProgress === Number(entry.progress) && cloud.progress === Number(entry.progress) / 100);
  check('cloud position is marked for cross-device restore', cloud.positionSource === 'cloud');
  check('cloud anchor text is preserved without page numbers', cloud.cloudAnchorText === '自序 命运光轮');
  cloud.textProgress = 0.82;
  cloud.progress = 0.82;
  check('legacy lower cloud progress never regresses local', syncTest.applyCloudPosition(cloud, 20) === false);

  const stamped = { zenProgress: 80, progress: 0.8, textProgress: 0.8, progressUpdatedAt: 200, deviceId: 'device-a' };
  check('newer local timestamp preserves local progress', syncTest.applyCloudPosition(stamped, 20, { updatedAt: 100 }) === false);
  check('newer remote timestamp permits an intentional regression', syncTest.applyCloudPosition(stamped, 20, { updatedAt: 300, deviceId: 'device-b' }) === true && stamped.zenProgress === 20);
}

function testURLPolicy() {
  const accepted = ['https://example.com/dav', 'http://localhost:8080/dav', 'http://127.0.0.1/dav', 'http://[::1]:8080/dav'];
  for (const value of accepted) {
    let ok = true;
    try { validateServer(value); } catch { ok = false; }
    check('secure URL accepted: ' + value, ok);
  }
  const rejected = ['http://example.com/dav', 'http://localhost.evil.test/dav', 'http://127.0.0.1.evil.test/dav', 'ftp://localhost/dav'];
  for (const value of rejected) {
    let ok = false;
    try { validateServer(value); } catch { ok = true; }
    check('unsafe URL rejected: ' + value, ok);
  }
  let downgrade = false;
  try { assertNoDowngrade('https://example.com/dav', 'http://127.0.0.1/dav'); } catch { downgrade = true; }
  check('HTTPS to HTTP redirect downgrade is rejected', downgrade);
  let clientRejected = false;
  try { new WebDAVClient({ server: 'http://example.com', username: 'u', password: 'p' }); } catch { clientRejected = true; }
  check('client layer rejects non-loopback HTTP', clientRejected);
}

async function testRedirectPolicy() {
  const sameOrigin = await clientFor('easyread').getBuffer('redirect-same');
  check('same-origin redirect still works', sameOrigin.toString('utf8') === 'same-origin');

  let rejected = false;
  try { await clientFor('easyread').getBuffer('redirect-cross'); } catch (error) { rejected = /跨主机/.test(String(error.message || error)); }
  check('cross-origin redirect is rejected', rejected);
  check('cross-origin redirect target is never contacted', redirectTargetRequests === 0);
}

async function testManifestFailures() {
  for (const mode of ['500', 'bad-json']) {
    resetCloud();
    library.data.books = [localBook('must-not-upload', 'content', 0.1, 10)];
    if (mode === '500') manifestStatus = 500;
    else setResource(keyFor('manifest.json'), '{broken-json');
    const before = resourceVersion;
    log.length = 0;
    const result = await webdavSync.sync('upload');
    check(`manifest ${mode} aborts upload`, result.ok === false);
    check(`manifest ${mode} performs no PUT`, !log.some((line) => line.startsWith('PUT ')), log.join(', '));
    check(`manifest ${mode} leaves cloud resources unchanged`, resourceVersion === before);
    check(`manifest ${mode} preserves lastError`, webdav.data.settings.lastError.length > 0);
  }

  resetCloud();
  setResource(keyFor('manifest.json'), JSON.stringify({ app: 'readerZen', dataPath: '' }));
  propfindFailures.set(keyFor('snapshots'), 500);
  log.length = 0;
  const result = await webdavSync.sync('upload');
  check('PROPFIND failure aborts instead of using an empty cloud', result.ok === false && /500/.test(result.error));
  check('PROPFIND failure performs no PUT', !log.some((line) => line.startsWith('PUT ')));
}

async function testConditionalConflict() {
  resetCloud();
  const baseEntry = {
    objectID: 'book-a', displayName: 'A', fileType: 'txt', fileSize: '1', progress: '10',
    updatedAt: 100, progressUpdatedAt: 100, deviceId: 'a', isRemove: 0,
    extraJSON: JSON.stringify({ webdav: { path: 'objects/books/a.txt' } }),
  };
  const desired = Object.assign({}, baseEntry, { progress: '20', updatedAt: 200, progressUpdatedAt: 200 });
  seedSnapshot([baseEntry]);
  const remoteEntryB = Object.assign({}, baseEntry, {
    objectID: 'book-b', displayName: 'B', progress: '30',
    extraJSON: JSON.stringify({ webdav: { path: 'objects/books/b.txt' } }),
  });
  let conflicts = 0;
  onRootPut = ({ response }) => {
    if (conflicts++) return false;
    const latestA = Object.assign({}, baseEntry, { progress: '15', updatedAt: 150, progressUpdatedAt: 150 });
    setResource(keyFor('snapshots/remote/readerzen.json'), JSON.stringify({ files: [latestA, remoteEntryB] }));
    setResource(keyFor('manifest.json'), JSON.stringify({ dataPath: 'snapshots/remote/readerzen.json', snapshots: [] }));
    send(response, 412, 'concurrent writer');
    return true;
  };
  await syncTest.publish(clientFor('easyread'), [desired], 'snapshots/base/readerzen.json', { baseFiles: [baseEntry] });
  const manifest = readRemoteJSON('manifest.json');
  const payload = readRemoteJSON(manifest.dataPath);
  const a = payload.files.find((entry) => entry.objectID === 'book-a');
  check('manifest conflict rereads, merges and retries', conflicts === 2 && payload.files.length === 2);
  check('local newer regression survives the merge', a && a.progress === '20');
  check('unrelated concurrent book survives the merge', payload.files.some((entry) => entry.objectID === 'book-b'));
  const rootPuts = requests.filter((item) => item.method === 'PUT' && item.path === keyFor('manifest.json'));
  check('root writes use If-Match ETags', rootPuts.length === 2 && rootPuts.every((item) => !!item.headers['if-match']));
}

async function testPartialAndRepairs() {
  resetCloud();
  const good = remoteEntry('good-book', 'good-content');
  const bad = remoteEntry('bad-book', 'bad-content');
  seedSnapshot([good.entry, bad.entry]);
  getFailures.set(keyFor(bad.remotePath), 500);
  let result = await webdavSync.sync('download');
  check('partial download returns ok:false and partial:true', result.ok === false && result.partial === true);
  check('partial download reports exact count and name', result.failures.length === 1 && result.failureDetails[0].name === 'bad-book');
  check('successful item is still downloaded', result.downloaded === 1 && library.data.books.length === 1);
  check('partial download keeps lastError', !!webdav.data.settings.lastError && /bad-book/.test(webdav.data.settings.lastError));

  resetCloud();
  const repair = remoteEntry('repair-book', 'correct-content');
  seedSnapshot([repair.entry]);
  const cloudDir = path.join(supportDir(), 'CloudBooks');
  fs.mkdirSync(cloudDir, { recursive: true });
  const target = path.join(cloudDir, path.basename(repair.remotePath));
  library.data.books = [{
    id: 'repair-local', source: 'webdav', objectID: repair.entry.objectID, remotePath: repair.remotePath,
    title: 'repair-book', format: 'TXT', path: target, progress: 0, textProgress: 0, zenProgress: 0,
  }];
  result = await webdavSync.sync('download');
  check('missing existing file is downloaded again', result.downloaded === 1 && fs.readFileSync(target, 'utf8') === 'correct-content');
  fs.writeFileSync(target, 'xxxxxxx-content');
  result = await webdavSync.sync('download');
  check('same-size SHA mismatch is downloaded again', result.repaired === 1 && fs.readFileSync(target, 'utf8') === 'correct-content');
  check('verified downloads leave no temporary files', fs.readdirSync(cloudDir).every((name) => !name.endsWith('.tmp')));

  resetCloud();
  const outside = remoteEntry('outside-book', 'cloud-correct');
  seedSnapshot([outside.entry]);
  const userPath = path.join(testAppData, 'user-owned.txt');
  fs.writeFileSync(userPath, 'user-data-do-not-overwrite');
  library.data.books = [{
    id: 'outside-local', source: 'webdav', objectID: outside.entry.objectID, remotePath: outside.remotePath,
    title: 'outside-book', format: 'TXT', path: userPath, progress: 0, textProgress: 0, zenProgress: 0,
  }];
  result = await webdavSync.sync('download');
  check('corrupt user file outside CloudBooks is not overwritten', fs.readFileSync(userPath, 'utf8') === 'user-data-do-not-overwrite');
  check('repair downloads into CloudBooks and updates the trusted record', result.downloaded === 1 && syncTest.cloudPath(library.data.books[0].path));

  resetCloud();
  const legacy = remoteEntry('legacy-size', 'right-size', 0, { legacyName: true, noSha: true });
  seedSnapshot([legacy.entry]);
  const legacyTarget = path.join(cloudDir, path.basename(legacy.remotePath));
  fs.writeFileSync(legacyTarget, 'wrong');
  library.data.books = [{
    id: 'legacy-local', source: 'webdav', objectID: legacy.entry.objectID, remotePath: legacy.remotePath,
    title: 'legacy-size', format: 'TXT', path: legacyTarget, progress: 0, textProgress: 0, zenProgress: 0,
  }];
  result = await webdavSync.sync('download');
  check('legacy record without SHA at least enforces size', result.repaired === 1 && fs.readFileSync(legacyTarget, 'utf8') === 'right-size');
}

async function testPartialUploadAndProgress() {
  resetCloud();
  const one = localBook('upload-one', 'one-content', 0.1, 100);
  const two = localBook('upload-two', 'two-content', 0.2, 100);
  library.data.books = [one, two];
  const twoDigest = crypto.createHash('sha256').update(Buffer.from('two-content')).digest('hex');
  putFailures.set(keyFor(`objects/books/${twoDigest}.txt`), 500);
  const result = await webdavSync.sync('upload');
  check('partial upload is not reported as success', result.ok === false && result.partial === true);
  check('partial upload reports failed title', result.uploaded === 1 && result.failureDetails[0].name === 'upload-two');
  const manifest = readRemoteJSON('manifest.json');
  const payload = readRemoteJSON(manifest.dataPath);
  check('successful uploads are still published conditionally', payload.files.length === 1 && payload.files[0].displayName === 'upload-one');
  check('deviceId is persistent and installation-specific', /^[a-f0-9-]{36}$/.test(webdav.data.settings.deviceId));

  resetCloud();
  const local = localBook('regression-book', 'regression-content', 0.2, 500);
  const digest = crypto.createHash('sha256').update(Buffer.from('regression-content')).digest('hex');
  const remotePath = `objects/books/${digest}.txt`;
  local.objectID = 'regression-id';
  local.remotePath = remotePath;
  local.sha256 = digest;
  local.deviceId = 'device-z';
  library.data.books = [local];
  const remote = {
    objectID: 'regression-id', displayName: 'regression-book', fileType: 'txt', fileSize: String(fs.statSync(local.path).size),
    progress: '80', updatedAt: 100, progressUpdatedAt: 100, deviceId: 'device-a', isRemove: 0,
    extraJSON: JSON.stringify({ webdav: { path: remotePath, sha256: digest } }),
  };
  seedSnapshot([remote]);
  const regression = await webdavSync.sync('upload');
  const regressedPayload = readRemoteJSON(readRemoteJSON('manifest.json').dataPath);
  check(
    'newer local progress may intentionally move backwards',
    regression.ok && regressedPayload.files[0].progress === '20',
    JSON.stringify({ ok: regression.ok, error: regression.error, localAt: local.progressUpdatedAt, progress: regressedPayload.files[0] && regressedPayload.files[0].progress, entryAt: regressedPayload.files[0] && regressedPayload.files[0].progressUpdatedAt, positions: regression.positions })
  );
}

async function testBodyStallRecovery() {
  resetCloud();
  const stalled = remoteEntry('stalled-book', 'stalled-content');
  seedSnapshot([stalled.entry]);
  stallPaths.add(keyFor(stalled.remotePath));
  const started = Date.now();
  const result = await webdavSync.sync('download');
  check('stalled response body rejects promptly', result.ok === false && Date.now() - started < 1500, result.error);
  check('stalled body resets running state', syncTest.state().running === false);
  stallPaths.clear();
  const recovered = await webdavSync.sync('download');
  check('a later sync can run after body stall', recovered.ok === true && recovered.downloaded === 1, recovered.error);
}

async function testRemoteDeletion() {
  resetCloud();
  const cloudDir = path.join(supportDir(), 'CloudBooks');
  fs.mkdirSync(cloudDir, { recursive: true });

  // A book this device previously downloaded from the cloud.
  const content = 'deleted-on-phone';
  const digest = crypto.createHash('sha256').update(Buffer.from(content)).digest('hex');
  const remotePath = `objects/books/${digest}.txt`;
  const target = path.join(cloudDir, `${digest}.txt`);
  fs.writeFileSync(target, content);
  const cloudBook = {
    id: 'cloud-gone', source: 'webdav', objectID: 'gone-id', remotePath, sha256: digest,
    title: 'gone-book', format: 'TXT', path: target, progress: 0.3, textProgress: 0.3, zenProgress: 30,
    progressUpdatedAt: 100,
  };
  // A local folder import with identical content; a tombstone must never touch it.
  const folderBook = localBook('folder-copy', content, 0.1, 50);
  library.data.books = [cloudBook, folderBook];

  // The phone deleted the book: tombstone entry, object file pruned.
  const tombstone = {
    objectID: 'gone-id', displayName: 'gone-book', fileType: 'txt', fileSize: String(Buffer.byteLength(content)),
    progress: '30', updatedAt: 200, progressUpdatedAt: 200, isRemove: 1, deleteDate: 200,
    extraJSON: JSON.stringify({ webdav: { path: remotePath, sha256: digest } }),
  };
  seedSnapshot([tombstone]);

  const result = await webdavSync.sync('download');
  check('remote deletion syncs without failure', result.ok === true, result.error);
  check('remote deletion removes the local record', result.removed === 1 && !library.data.books.some((book) => book.id === 'cloud-gone'));
  check('remote deletion deletes the CloudBooks file', !fs.existsSync(target));
  check('local folder copy with identical content survives', library.data.books.some((book) => book.id === folderBook.id) && fs.existsSync(folderBook.path));

  // The follow-up full sync must neither fail nor resurrect the deleted entry.
  const follow = await webdavSync.sync('auto');
  check('full sync after remote deletion succeeds', follow.ok === true, follow.error);
  const payload = readRemoteJSON(readRemoteJSON('manifest.json').dataPath);
  const tombstones = payload.files.filter((entry) => entry.objectID === 'gone-id');
  check('deleted entry is not resurrected', tombstones.length === 1 && Number(tombstones[0].isRemove) === 1, JSON.stringify(payload.files));
  const live = payload.files.filter((entry) => Number(entry.isRemove) === 0);
  check('surviving folder copy uploads as a brand-new entry', live.length === 1 && live[0].objectID !== 'gone-id');

  // Upload-only direction honours the tombstone too, instead of re-uploading.
  resetCloud();
  fs.writeFileSync(target, content);
  library.data.books = [Object.assign({}, cloudBook)];
  seedSnapshot([tombstone]);
  const uploadOnly = await webdavSync.sync('upload');
  check('upload-only applies remote deletion', uploadOnly.ok === true && uploadOnly.removed === 1 &&
    !library.data.books.some((book) => book.id === 'cloud-gone') && !fs.existsSync(target), uploadOnly.error);
  const uploadPayload = readRemoteJSON(readRemoteJSON('manifest.json').dataPath);
  const kept = uploadPayload.files.filter((entry) => entry.objectID === 'gone-id');
  check('upload-only preserves the tombstone and adds nothing', kept.length === 1 && Number(kept[0].isRemove) === 1 && uploadPayload.files.length === 1);
}

async function main() {
  await new Promise((resolve) => redirectTarget.listen(0, '127.0.0.1', resolve));
  redirectTargetUrl = `http://127.0.0.1:${redirectTarget.address().port}`;
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
  base = `http://127.0.0.1:${server.address().port}/dav`;
  console.log('fake WebDAV on ' + base + '\n');

  // Original 坚果云/ZenReader compatibility checks.
  collections = new Set(['/dav']);
  resources = new Map();
  log.length = 0;
  jianguoyunMissing401 = true;
  let client = clientFor('zenreader');
  let info = await client.verify();
  check('zenreader root is <server>/ZenReader/v1', info.root === base + '/ZenReader/v1', info.root);
  check('missing folder is created', collections.has('/dav/ZenReader') && collections.has('/dav/ZenReader/v1'));
  check('the layout is never nested inside itself', !log.some((line) => /ZenReader\/v1\/ZenReader/.test(line)));
  check('account root was probed first', log[0] === 'PROPFIND /dav/');
  check('verify is idempotent', (await client.verify()).root === base + '/ZenReader/v1');
  collections = new Set(['/dav']);
  let message = '';
  try { await clientFor('zenreader', 'wrong').verify(); } catch (error) { message = String(error.message || error); }
  check('wrong password is still reported as such', /密码/.test(message), message);
  check('pasted layout path is stripped', normalizeServer('https://dav.jianguoyun.com/dav/ZenReader/v1') === 'https://dav.jianguoyun.com/dav');

  testCloudRecordMatching();
  testURLPolicy();
  await testRedirectPolicy();
  await testManifestFailures();
  await testConditionalConflict();
  await testPartialAndRepairs();
  await testPartialUploadAndProgress();
  await testBodyStallRecovery();
  await testRemoteDeletion();

  const duplicate = await Promise.all([webdavSync.sync('download'), webdavSync.sync('download')]);
  check('duplicate sync calls do not start two operations', duplicate.filter((item) => item.error === '正在同步中').length === 1);
}

main()
  .catch((error) => {
    failures++;
    console.error(error);
  })
  .finally(async () => {
    for (const socket of sockets) socket.destroy();
    await new Promise((resolve) => server.close(resolve));
    await new Promise((resolve) => redirectTarget.close(resolve));
    console.log('\n' + (failures ? '✗ ' + failures + ' failures' : '✓ webdav sync OK') + ' (' + checks + ' checks)');
    process.exitCode = failures ? 1 : 0;
  });
