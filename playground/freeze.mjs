// Makes the page's engine of selfhost/play.weir's module: std's files, and the interfaces its modules
// are read by, are put in the module's memory once, as a run that was handed them leaves it, so the
// page fetches one file and no request reads std again.
//
// The module is run here on a program that uses what most do. What of its memory is not zeros then,
// but the stack of a run that is over, becomes the module's data; the rest of the module stays.
// Usage: node playground/freeze.mjs <module.wasm> <out.wasm>   (`just playground`)
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { packed, run } from "../selfhost/wasm/host.js";

// The first bytes of the memory, the stack of what lies there (selfhost/wasm/module.weir).
const STACK = 1 << 22;
const PAGE = 1 << 16;
// Zeros fewer than this between two pieces of data are data: a piece has a header.
const GAP = 64;

const [from, to] = process.argv.slice(2);
const bytes = readFileSync(from);
const dir = new URL("../std/", import.meta.url);
const files = Object.fromEntries(readdirSync(dir).filter((f) => /\.(weir|iface)$/.test(f) || f === "weir.pkg").sort()
  .map((f) => [`std/${f}`, readFileSync(new URL(f, dir))]));
let memory;
const said = [];
const status = run(new WebAssembly.Module(bytes), {
  args: ["weir", "ready"],
  env: { WEIR_ROOT: "/", WEIR_DEVICE: "sim" },
  files: packed(files),
  write: (_, b) => said.push(Buffer.from(b)),
  over: (m) => (memory = new Uint8Array(m.buffer)),
});
if (status !== 0) throw new Error(`the module ended with ${status}: ${Buffer.concat(said)}`);

const leb = (n) => {
  const out = [];
  for (; n > 127; n = Math.floor(n / 128)) out.push((n % 128) | 128);
  return [...out, n];
};
// An address in `i32.const`, whose number has a sign.
const signed = (n) => {
  const out = leb(n);
  if (out.at(-1) & 64) out.splice(-1, 1, out.at(-1) | 128, 0);
  return out;
};
const section = (id, parts) => {
  const n = parts.reduce((n, p) => n + p.length, 0);
  return Buffer.concat([Buffer.from([id, ...leb(n)]), ...parts.map((p) => Buffer.from(p))]);
};

const pieces = [];
for (let at = STACK; at < memory.length; ) {
  while (at < memory.length && memory[at] === 0) at++;
  let end = at;
  for (let zeros = 0, k = at; k < memory.length && zeros < GAP; k++) {
    if (memory[k] === 0) zeros++;
    else {
      zeros = 0;
      end = k + 1;
    }
  }
  if (at < end) pieces.push([at, end]);
  at = Math.max(end, at + 1);
}
const data = section(11, [leb(pieces.length), ...pieces.flatMap(([a, b]) => [[0, 0x41, ...signed(a), 0x0b, ...leb(b - a)], memory.subarray(a, b)])]);

// The module again, with this data in the place of its own, and memory for it from the start.
const out = [bytes.subarray(0, 8)];
for (let at = 8; at < bytes.length; ) {
  const start = at;
  const id = bytes[at++];
  let n = 0;
  for (let shift = 1; ; shift *= 128) {
    const b = bytes[at++];
    n += (b & 127) * shift;
    if (b < 128) break;
  }
  at += n;
  if (id === 5) out.push(section(5, [[1, 0, ...leb(memory.length / PAGE)]]));
  else if (id === 11) out.push(data);
  else out.push(bytes.subarray(start, at));
}
writeFileSync(to, Buffer.concat(out));
console.log(`${to}: ${bytes.length} bytes of module, ${data.length} of them and std's as data in ${pieces.length} pieces, ${memory.length >> 20} MiB of memory`);
