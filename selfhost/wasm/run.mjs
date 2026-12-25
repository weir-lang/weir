// Runs a module of selfhost/wasm.weir under node: `node run.mjs [--dir <path>].. p.wasm [arguments]`. The
// files under each directory are the program's, by their paths from here, and what it writes is
// written there.
import { mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync, writeSync } from "node:fs";
import { dirname, join } from "node:path";
import { packed, run } from "./host.js";

const args = process.argv.slice(2);
const files = {};
const add = (path) => {
  if (statSync(path).isDirectory()) {
    for (const name of readdirSync(path)) add(join(path, name));
  } else {
    files[path] = readFileSync(path);
  }
};
while (args[0] === "--dir") {
  add(args[1]);
  args.splice(0, 2);
}
const module = new WebAssembly.Module(readFileSync(args[0]));
const all = (fd, b) => {
  for (let at = 0; at < b.length; ) at += writeSync(fd, b, at);
};
process.exitCode = run(module, {
  args,
  env: process.env,
  files: packed(files),
  input: process.stdin.isTTY ? undefined : readFileSync(0),
  write: all,
  keep(path, bytes) {
    if (bytes === null) return rmSync(path, { force: true });
    mkdirSync(dirname(path) || ".", { recursive: true });
    writeFileSync(path, bytes);
  },
});
