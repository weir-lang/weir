// Runs the engine off the page's thread (engine.js `server`). A trap (the host's native stack, see
// playground/.cargo/config.toml) leaves the instance unusable, so the next request gets a fresh one.
import { server } from "./engine.js";

async function fetched(path, recipe) {
  const r = await fetch(path);
  if (!r.ok) throw new Error(`${path}: HTTP ${r.status} (run \`just ${recipe}\`)`);
  return r;
}

// Streaming compiles while the bytes arrive, and only a streamed module enters Chrome's code cache.
const rust = async () => WebAssembly.compileStreaming(await fetched("weir_playground.wasm", "playground"));

// The toolchain written in Weir, with std's files, which it reads as `weir` does.
async function weir() {
  const [{ load }, module, std] = await Promise.all([
    import("./weir.js"),
    fetched("weir_self.wasm", "playground-self").then((r) => WebAssembly.compileStreaming(r)),
    fetched("std.pack", "playground-self").then((r) => r.arrayBuffer()),
  ]);
  return { load, module, std: new Uint8Array(std) };
}

const own = new URLSearchParams(location.search).get("engine") === "weir";
const compile = own ? weir : rust;

// Started with the worker, so the download overlaps the page's own loading; the first request
// takes it, and any later one compiles afresh. Its failure is the first request's to report.
let started = compile();
started.catch(() => {});
const evaluate = server(() => {
  const m = started ?? compile();
  started = null;
  return m;
}, own ? (made) => made.load(made) : undefined);

self.onmessage = async ({ data: { id, req } }) => postMessage({ id, ...(await evaluate(req)) });
