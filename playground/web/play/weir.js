// The page's engine: the toolchain written in Weir, selfhost/play.weir compiled to WebAssembly by
// selfhost/wasm.weir and frozen with std in its memory (playground/freeze.mjs). It runs once for each
// request, over the request's files, from the memory it was frozen with: no request sees another's,
// and one that ends badly spoils nothing.
import { packed, run } from "./host.js";

const ENTRY = "main.weir";
// What the page allows a program: less than `weir run` and `weir explore` do on a command line.
const FUEL = ["--max-fuel", "1000000"];
const SEARCH = ["--max-paths", "4096", "--total-fuel", "64000000"];
// A replay runs to its end, but the page shows no more of its steps than this.
const STEPS = 20000;

// A path's `true` answers, as `weir explore` prints them after `coin:`.
export function coins({ coins = [], pauses = [], weak = [] }) {
  return [...coins, ...pauses.map((i) => `p${i}`), ...weak.map((i) => `w${i}`)].join(",") || "(none)";
}

// The arguments of `weir` that ask what `req`, `{cmd, files: {path: text}, …}`, does.
export function asked(req) {
  const gate = req.unchecked ? ["--unchecked"] : [];
  switch (req.cmd) {
    case "fmt": return ["fmt", req.file ?? ENTRY];
    case "run": return ["run", ...gate, ...FUEL, ENTRY];
    case "explore": return ["explore", ...gate, ...SEARCH, ENTRY];
    case "trace": return ["run", ...gate, ...FUEL, "--trace-steps", "--coins", coins(req), ENTRY];
    case "check": return ["check", ENTRY];
    // A module's own lines are asked of it as a library.
    case "explain": return ["check", "--explain", `${req.line}`, ...((req.file ?? ENTRY) === ENTRY ? [] : ["--lib"]), req.file ?? ENTRY];
    case "interface": return ["interface", ENTRY];
    case "elaborate": return ["elaborate", ENTRY];
    case "llvm": return ["build", "--emit-llvm", ENTRY];
    case "query": return ["query", req.kind, req.target, ENTRY];
    case "hover":
    case "definition": return [req.cmd, req.file ?? ENTRY, `${req.line}`, `${req.col ?? 1}`];
    default: throw new Error(`unknown command \`${req.cmd}\``);
  }
}

// `module` is the compiled `WebAssembly.Module`, whose runs share its code. Answers what answers a
// request: `{exit, text, diagnostics}`, the exit status and the output of the command, both streams
// in the order they were written, and what `weir check --format json` lists; with `paths` for an
// exploration, a path to each outcome, and `file`, `line` and `col` for a definition.
export async function load(module) {
  return function evaluate(req) {
    // A character may come in two writes.
    const dec = new TextDecoder();
    let text = "";
    const kept = {};
    // How many steps are still shown: a line each, on the standard error.
    let steps = req.cmd === "trace" ? STEPS : Infinity;
    const exit = run(module, {
      args: ["weir", ...asked(req)],
      env: { WEIR_ROOT: "/", WEIR_DEVICE: "sim" },
      files: packed(req.files),
      write(fd, bytes) {
        if (fd === 2 && steps !== Infinity) {
          if (steps < 0) return;
          for (const b of bytes) if (b === 10) steps--;
          if (steps < 0) bytes = new TextEncoder().encode(`… more than ${STEPS} steps\n`);
        }
        text += dec.decode(bytes, { stream: true });
      },
      keep: (path, bytes) => (kept[path] = new TextDecoder().decode(bytes ?? new Uint8Array(0))),
    });
    text += dec.decode();
    const diagnostics = kept["found.json"] ? JSON.parse(kept["found.json"]).diagnostics : [];
    if (req.cmd === "explore") return { exit, text, diagnostics, paths: JSON.parse(kept["paths.json"] ?? "[]") };
    if (req.cmd === "definition" && exit === 0) {
      const [, file, line, col] = /^(.*) (\d+) (\d+)\n$/s.exec(text);
      return { exit, text: "", diagnostics, file, line: +line, col: +col };
    }
    // A replayed path starts with the choices it replays, where it ran.
    if (req.cmd === "trace" && !diagnostics.some((d) => d.severity === "error")) text = `coin: ${coins(req)}\n${text}`;
    return { exit, text, diagnostics };
  };
}

// The worker's engine (worker.js): answers requests one at a time, in the order they came. A run that
// traps is the answer to its request; a failed `compile` (the fetch with it) is tried again by the
// next request, never kept. `make`: `load` but in tests.
export function server(compile, make = load) {
  let engine = null;
  let last = Promise.resolve();
  const answer = async (req) => {
    try {
      engine ??= compile().then(make).catch((e) => {
        engine = null;
        throw e;
      });
      return (await engine)(req);
    } catch (e) {
      return { exit: -1, text: `engine trap: ${e.message}`, diagnostics: [] };
    }
  };
  return (req) => (last = last.then(() => answer(req)));
}
