// Writes std's files, and the interfaces its modules are read by, as the toolchain written in Weir
// reads them in the page (weir.js `load`).
// Usage: node playground/pack.mjs <out>
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { packed } from "../selfhost/wasm/host.js";

const [out] = process.argv.slice(2);
const std = new URL("../std/", import.meta.url);
const names = readdirSync(std).filter((f) => /\.(weir|iface)$/.test(f) || f === "weir.pkg").sort();
writeFileSync(out, packed(Object.fromEntries(names.map((f) => [`std/${f}`, readFileSync(new URL(f, std))]))));
