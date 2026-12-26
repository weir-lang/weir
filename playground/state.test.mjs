// The page's state without a page: answers that arrive after an edit, and the worker's engine
// across traps and failed fetches (docs/state-machines.md, the playground's machines).
// Usage: node --test playground/   (`just playground-test`)
import { test } from "node:test";
import assert from "node:assert/strict";
import { copyFileSync } from "node:fs";
import { gutterMarks, Program } from "./web/play/program.js";

// weir.js imports the host's side beside itself, where `just playground-engine` puts it.
copyFileSync(new URL("../selfhost/wasm/host.js", import.meta.url), new URL("./web/play/host.js", import.meta.url));
const { coins, server } = await import("./web/play/weir.js");

// A fix inserting `mut ` at 1:5 of main.weir.
const fix = { edits: [{ location: { file: "main.weir", line: 1, col: 5, end_line: 1, end_col: 5 }, new_text: "mut " }] };

test("a fix applies once: a second click edits nothing", () => {
  const p = new Program({ "main.weir": "let x = 1;" });
  const at = p.edits;
  assert.equal(p.applyFix(fix, at), true);
  assert.equal(p.applyFix(fix, at), false);
  assert.equal(p.files["main.weir"], "let mut x = 1;");
});

test("a fix offered before an edit is refused", () => {
  const p = new Program({ "main.weir": "let x = 1;" });
  const at = p.edits;
  p.set("main.weir", "// note\nlet x = 1;");
  assert.equal(p.applyFix(fix, at), false);
  assert.equal(p.files["main.weir"], "// note\nlet x = 1;");
});

test("formatting lands in the file sent, whichever tab is active", () => {
  const p = new Program({ "main.weir": "fn main(){}", "util.weir": "pub fn f(){}" });
  const sent = p.files["main.weir"];
  // The user switches to util.weir while main.weir is formatted: nothing about util changes.
  assert.equal(p.formatted("main.weir", sent, "fn main() {}\n"), true);
  assert.equal(p.files["main.weir"], "fn main() {}\n");
  assert.equal(p.files["util.weir"], "pub fn f(){}");
});

test("formatting of a file edited meanwhile is dropped", () => {
  const p = new Program({ "main.weir": "fn main(){}" });
  const sent = p.files["main.weir"];
  p.set("main.weir", "fn main(){ g(); }");
  assert.equal(p.formatted("main.weir", sent, "fn main() {}\n"), false);
  assert.equal(p.files["main.weir"], "fn main(){ g(); }");
});

test("a replaced program makes every earlier answer stale", () => {
  const p = new Program({ "main.weir": "let x = 1;" });
  const at = p.edits;
  p.replace({ "main.weir": "let x = 1;" });
  assert.equal(p.fresh(at), false);
  assert.equal(p.applyFix(fix, at), false);
});

// `weir check --format json`'s answer for a function lacking `Alloc` at lines 2 and 3, one
// S-Cap with a note (docs/surface.md §12), beside a warning at line 3.
const folded = [
  {
    code: "S-Cap", severity: "error",
    primary: { file: "main.weir", line: 2, col: 13, end_line: 2, end_col: 24 },
    message: "no `Alloc` capability in scope; 1 other use in `build` needs `Alloc` too",
    notes: [{ location: { file: "main.weir", line: 3, col: 13, end_line: 3, end_col: 25 }, message: "`Alloc` is needed here too" }],
    chain: [], fixes: [],
  },
  {
    code: "S-UnusedVar", severity: "warning",
    primary: { file: "main.weir", line: 3, col: 9, end_line: 3, end_col: 10 },
    message: "unused variable `b`", notes: [], chain: [], fixes: [],
  },
];

test("an S-Cap marks each of its uses, its notes' lines too, as an error", () => {
  const marks = gutterMarks(folded);
  assert.deepEqual([...marks["main.weir"]], [[2, "err"], [3, "err"]]);
});

test("a path is written as `weir explore` prints it", () => {
  assert.equal(coins({ coins: [0, 3], pauses: [1], weak: [2] }), "0,3,p1,w2");
  assert.equal(coins({ coins: [], pauses: [], weak: [] }), "(none)");
  assert.equal(coins({}), "(none)");
});

// An engine made from a module for the `n`th time answers with `n` and traps on `{trap: true}`.
function engines() {
  let made = 0;
  return async () => {
    const n = ++made;
    return (req) => {
      if (req.trap) throw new Error("unreachable");
      return { exit: 0, text: `${n}:${req.i}`, diagnostics: [] };
    };
  };
}

test("a failed compile is tried again by the next request", async () => {
  let compiles = 0;
  const evaluate = server(async () => {
    if (++compiles === 1) throw new Error("offline");
    return {};
  }, engines());
  assert.equal((await evaluate({ i: 0 })).exit, -1);
  assert.equal((await evaluate({ i: 1 })).text, "1:1");
  assert.equal(compiles, 2);
});

test("requests sent together share one module, in order; a trap answers its own request alone", async () => {
  let compiles = 0;
  const evaluate = server(async () => (compiles++, {}), engines());
  const answers = await Promise.all([evaluate({ i: 0 }), evaluate({ i: 1 }), evaluate({ i: 2, trap: true }), evaluate({ i: 3 })]);
  assert.deepEqual(answers.map((a) => a.text), ["1:0", "1:1", "engine trap: unreachable", "1:3"]);
  assert.equal(compiles, 1);
});
