// The toolchain written in Weir as the page's engine: selfhost/play.weir compiled to WebAssembly by
// selfhost/wasm.weir, run once for each request over files in memory. `load` answers as engine.js's
// does, so `server` and the smoke test take either.
import { packed, run } from "./host.js";

const ENTRY = "main.weir";
// What the page allows a program (playground/src/lib.rs runs on the same).
const FUEL = ["--max-fuel", "1000000"];
const SEARCH = ["--max-paths", "4096", "--total-fuel", "64000000"];
const STEPS = "20000";

// A path's `true` answers, as `weir explore` prints them after `coin:`.
function coins({ coins = [], pauses = [], weak = [] }) {
  const trues = (a, pre) => a.flatMap((c, i) => (c ? [`${pre}${i}`] : []));
  return [...trues(coins, ""), ...trues(pauses, "p"), ...trues(weak, "w")].join(",") || "(none)";
}

// The arguments of `weir` that ask what `req` does.
function asked(req) {
  const gate = req.unchecked ? ["--unchecked"] : [];
  switch (req.cmd) {
    case "fmt": return ["fmt", req.file ?? ENTRY];
    case "run": return ["run", ...gate, ...FUEL, ENTRY];
    case "explore": return ["explore", ...gate, ...SEARCH, ENTRY];
    case "trace": return ["run", ...gate, ...FUEL, "--trace-steps", STEPS, "--coins", coins(req), ENTRY];
    case "check": return ["check", ENTRY];
    case "explain": return ["check", "--explain", `${req.line}`, ENTRY];
    case "interface": return ["interface", ENTRY];
    case "elaborate": return ["elaborate", ENTRY];
    case "llvm": return ["build", "--emit-llvm", ENTRY];
    case "query": return ["query", req.kind, req.target, ENTRY];
    case "hover":
    case "definition": return [req.cmd, req.file ?? ENTRY, ...placed(req)];
    default: throw new Error(`unknown command \`${req.cmd}\``);
  }
}

// The page counts lines and characters from 1; the module, as editors do, from 0 and in UTF-16.
function placed({ files, file = ENTRY, line, col = 1 }) {
  const text = (files[file] ?? "").split("\n")[line - 1] ?? "";
  return [`${line - 1}`, `${[...text].slice(0, col - 1).join("").length}`];
}

// `module` is the compiled `WebAssembly.Module`, `std` the bytes of `packed` over std's files.
export async function load({ module, std }) {
  const dec = new TextDecoder();
  const own = Object.keys(unpacked(std));
  return function evaluate(req) {
    const mine = packed(req.files);
    const files = new Uint8Array(std.length + mine.length);
    files.set(std);
    files.set(mine, std.length);
    const out = [];
    const kept = {};
    const exit = run(module, {
      args: ["weir", ...asked(req)],
      env: { WEIR_ROOT: "/", WEIR_DEVICE: "sim" },
      files,
      write: (_, bytes) => out.push(bytes.slice()),
      keep: (path, bytes) => (kept[path.replace(/^\//, "")] = bytes),
    });
    const text = joined(out);
    if (req.cmd === "definition" && exit === 0) return { exit, text: "", diagnostics: [], ...declared(text, req.files) };
    const found = kept["found.json"];
    const answer = { exit, text, diagnostics: found ? JSON.parse(dec.decode(found)).diagnostics : [] };
    if (req.cmd === "explore") answer.paths = [];
    return answer;
  };

  function joined(parts) {
    // A character may come in two writes.
    const some = new TextDecoder();
    return parts.map((b) => some.decode(b, { stream: true })).join("") + some.decode();
  }

  // Where `text`, a file, a line and a column, says a name is declared, as the page counts.
  function declared(text, files) {
    const [, path, line, col] = /^\/?(.*) (\d+) (\d+)\n$/s.exec(text);
    const src = files[path] ?? (own.includes(path) ? dec.decode(unpacked(std)[path]) : "");
    const before = (src.split("\n")[line] ?? "").slice(0, col);
    return {
      file: path in files ? path : path.replace(/^std\//, "<std>/"),
      line: +line + 1,
      col: [...before].length + 1,
    };
  }
}

// `packed`'s files by path, their bytes in place.
function unpacked(bytes) {
  const words = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const files = {};
  for (let at = 0; at < bytes.length; ) {
    const path = words.getUint32(at, true);
    const text = words.getUint32(at + 4, true);
    const from = at + 8 + path;
    files[new TextDecoder().decode(bytes.subarray(at + 8, from))] = bytes.subarray(from, from + text);
    at = from + text;
  }
  return files;
}
