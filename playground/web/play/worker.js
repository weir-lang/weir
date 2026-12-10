// Runs the engine off the page's thread (engine.js `server`). A trap (the host's native stack, see
// playground/.cargo/config.toml) leaves the instance unusable, so the next request gets a fresh one.
import { server } from "./engine.js";

// Streaming compiles while the bytes arrive, and only a streamed module enters Chrome's code cache.
async function compile() {
  const r = await fetch("weir_playground.wasm");
  if (!r.ok) throw new Error(`weir_playground.wasm: HTTP ${r.status} (run \`just playground\`)`);
  return WebAssembly.compileStreaming(r);
}

// Started with the worker, so the download overlaps the page's own loading; the first request
// takes it, and any later one compiles afresh. Its failure is the first request's to report.
let started = compile();
started.catch(() => {});
const evaluate = server(() => {
  const m = started ?? compile();
  started = null;
  return m;
});

self.onmessage = async ({ data: { id, req } }) => postMessage({ id, ...(await evaluate(req)) });
