// What a module of selfhost/wasm.weir asks of its host, in a browser or under node: eight functions over
// bytes. A run starts with its arguments, its variables and its files, and tells of each file it
// writes; standard output and standard error come as they are written.

class Exit {
  constructor(status) {
    this.status = status;
  }
}

const NOTHING = new Uint8Array(0);

// The bytes `load` of selfhost/wasm/disk.weir reads: of each file the lengths of its path and its text,
// then the two.
export function packed(files) {
  const enc = new TextEncoder();
  const rows = Object.entries(files).map(([path, text]) => [
    enc.encode(path),
    typeof text === "string" ? enc.encode(text) : text,
  ]);
  const out = new Uint8Array(rows.reduce((n, [p, t]) => n + 8 + p.length + t.length, 0));
  const words = new DataView(out.buffer);
  let at = 0;
  for (const [p, t] of rows) {
    words.setUint32(at, p.length, true);
    words.setUint32(at + 4, t.length, true);
    out.set(p, at + 8);
    out.set(t, at + 8 + p.length);
    at += 8 + p.length + t.length;
  }
  return out;
}

// Runs `module`, a `WebAssembly.Module`, to its end; answers its exit status. `files` is `packed`'s
// bytes; `write(fd, bytes)` and `keep(path, bytes)`, null for a file that is gone, see what it writes;
// `over(memory)` the module's memory once it ended.
export function run(module, { args = ["weir"], env = {}, files = NOTHING, input = NOTHING, write, keep, over }) {
  const enc = new TextEncoder();
  const given = [
    enc.encode(args.map((a) => `${a}\0`).join("")),
    enc.encode(Object.entries(env).map(([k, v]) => `${k}=${v}\0`).join("")),
    files,
  ];
  let memory = null;
  let read = 0;
  const bytes = (at, n) => new Uint8Array(memory.buffer, at >>> 0, Number(n));
  const host = {
    host_take(what, at, room) {
      const b = given[what];
      if (room !== 0) bytes(at, Math.min(room >>> 0, b.length)).set(b.subarray(0, room >>> 0));
      return b.length;
    },
    host_write(fd, at, n) {
      write?.(fd, bytes(at, n >>> 0));
      return n;
    },
    host_read(at, n) {
      const some = input.subarray(read, read + (n >>> 0));
      bytes(at, some.length).set(some);
      read += some.length;
      return some.length;
    },
    host_keep(path, pathLen, at, n, there) {
      keep?.(new TextDecoder().decode(bytes(path, pathLen)), there ? bytes(at, n).slice() : null);
    },
    host_clock(which) {
      const ms = which === 0 ? Date.now() : performance.now();
      return BigInt(Math.round(ms * 1e6));
    },
    // Nothing else runs meanwhile, so to wait is to look at the clock where no thread may sleep.
    host_sleep(ns) {
      const ms = Number(ns) / 1e6;
      const until = performance.now() + ms;
      try {
        Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
      } catch {}
      while (performance.now() < until);
    },
    host_random(at, n) {
      // It answers 65,536 bytes at a time.
      for (let k = 0; k < n; k += 65536) crypto.getRandomValues(bytes(at + k, Math.min(n - k, 65536)));
    },
    host_exit(status) {
      throw new Exit(status & 0xff);
    },
  };
  // A C function the program links and nobody has here fails where it is called.
  for (const { name } of WebAssembly.Module.imports(module)) {
    host[name] ??= () => {
      throw new Error(`the host has no C function \`${name}\``);
    };
  }
  const { exports } = new WebAssembly.Instance(module, { host });
  memory = exports.memory;
  const ended = (f) => {
    try {
      f();
    } catch (e) {
      if (!(e instanceof Exit)) throw e;
      over?.(memory);
      return e.status;
    }
    throw new Error("the program did not say how it ended");
  };
  try {
    return ended(exports.weir_rt_wasm_start);
  } catch (e) {
    // The engine's stack ran out, or the one in memory below address 0.
    if (!(e instanceof RangeError)) throw e;
    return ended(exports.weir_rt_wasm_overflow);
  }
}
