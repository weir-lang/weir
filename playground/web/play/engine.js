// Host side of playground/src/lib.rs's ABI, shared by the page's worker and the node smoke test.

// `module` is the compiled `WebAssembly.Module`: its instances share its code, so a fresh one after
// a trap compiles nothing.
export async function load(module) {
  const instance = await WebAssembly.instantiate(module, {});
  const x = instance.exports;
  const enc = new TextEncoder();
  const dec = new TextDecoder();
  const text = () => dec.decode(new Uint8Array(x.memory.buffer, x.out_ptr(), x.out_len()));
  // `req` is `{cmd, files: {path: text}, …}` (lib.rs `Cmd::parse`); returns
  // `{exit, text, diagnostics, …}`. A trap throws, with the message of the panic that made it
  // (lib.rs `on_panic` leaves it where the answer goes); a trap that was no panic (the native
  // stack) leaves that empty.
  return function evaluate(req) {
    const bytes = enc.encode(JSON.stringify(req));
    const ptr = x.buf_alloc(bytes.length);
    new Uint8Array(x.memory.buffer, ptr, bytes.length).set(bytes);
    try {
      x.eval();
    } catch (e) {
      const panic = text();
      throw panic ? new Error(`${e.message}: ${panic}`, { cause: e }) : e;
    }
    return JSON.parse(text());
  };
}

// The worker's engine (worker.js): answers requests one at a time, in the order they came, each
// with the instance the last one left. A trap leaves an instance unusable, so the next request
// gets a fresh one (`make`: `load` but in tests); a failed `compile` (the fetch with it) is tried
// again by the next request, never kept.
export function server(compile, make = load) {
  let module = null;
  let engine = null;
  let last = Promise.resolve();
  const answer = async (req) => {
    try {
      module ??= compile().catch((e) => {
        module = null;
        throw e;
      });
      engine ??= await make(await module);
      return engine(req);
    } catch (e) {
      engine = null;
      return { exit: -1, text: `engine trap: ${e.message}`, diagnostics: [] };
    }
  };
  return (req) => (last = last.then(() => answer(req)));
}
