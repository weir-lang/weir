// The Worker behind `/api/*` and the engine (wrangler.jsonc `run_worker_first`; every other path
// is a static asset of web/ and never reaches it). `/api/*`: shared programs, each a program's
// files as deflated JSON, stored in D1 (`SHARES`, migrations/) under the name web/play/share.js
// `name` gives it. A name, once given, answers the same bytes forever: a claim never overwrites a
// row.
import { digest, name, NAME } from "./web/play/share.js";

const MAX = 64 * 1024;
// One statement, so a claim is atomic: a new row, or the row already there left as it is.
const CLAIM = "INSERT INTO shares (id, hash, body) VALUES (?1, ?2, ?3) ON CONFLICT (id) DO UPDATE SET id = id RETURNING hash";

const text = (status, body) => new Response(`${body}\n`, { status, headers: { "content-type": "text/plain; charset=utf-8" } });

async function post(request, db) {
  const tooBig = text(413, `a shared program is at most ${MAX / 1024} KiB compressed`);
  if (Number(request.headers.get("content-length") ?? 0) > MAX) return tooBig;
  const body = await request.arrayBuffer();
  if (body.byteLength > MAX) return tooBig;
  if (body.byteLength === 0) return text(400, "an empty program");
  const hash = digest(new Uint8Array(body));
  return text(200, await name(hash, (id) => db.prepare(CLAIM).bind(id, hash, body).first("hash")));
}

async function get(id, db) {
  const body = NAME.test(id) ? await db.prepare("SELECT body FROM shares WHERE id = ?1").bind(id).first("body") : null;
  if (body == null) return text(404, "no program is shared under this name");
  return new Response(new Uint8Array(body), {
    headers: { "content-type": "application/octet-stream", "cache-control": "public, max-age=31536000, immutable" },
  });
}

const ENGINE = "/play/weir_playground.wasm";

// The engine from its brotli-11 copy (`just playground-site`, playground/brotli.mjs), 1.9 MB where
// Cloudflare's on-the-fly compression is 2.6 MB or more. Sent encoded as stored (`encodeBody`);
// Cloudflare decodes it for a client that does not take brotli (the Worker always sees
// `accept-encoding: br, gzip`). The request's conditional headers go to the copy, whose ETag the
// answer carries. Without a copy, the plain asset. `wrangler dev` re-encodes to the first of gzip
// and br the client lists, so a browser gets gzip there.
async function engine(request, assets) {
  const br = await assets.fetch(new Request(new URL(`${ENGINE}.br`, request.url), request));
  if (br.status === 404) return assets.fetch(request);
  const headers = new Headers(br.headers);
  headers.set("content-type", "application/wasm");
  headers.set("content-encoding", "br");
  headers.set("vary", "accept-encoding");
  return new Response(br.body, { status: br.status, headers, encodeBody: "manual" });
}

export default {
  async fetch(request, env) {
    const { pathname } = new URL(request.url);
    if (pathname === ENGINE && (request.method === "GET" || request.method === "HEAD")) return engine(request, env.ASSETS);
    if (pathname === "/api/share" && request.method === "POST") return post(request, env.SHARES);
    const id = /^\/api\/share\/([^/]+)$/.exec(pathname)?.[1];
    if (id !== undefined && request.method === "GET") return get(id, env.SHARES);
    return text(404, "not found");
  },
};
