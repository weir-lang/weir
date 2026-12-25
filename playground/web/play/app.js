import { escape, highlight } from "../highlight.js";
import { lessons as parseLessons } from "./markdown.js";
import { gutterMarks, offsetOf, Program } from "./program.js";
import { b64url, NAME, names, unb64url } from "./share.js";

const $ = (id) => document.getElementById(id);
const code = $("code");
const codeStyle = getComputedStyle(code);
const STORE = "weir-playground-files";
const ENTRY = "main.weir";

// ── Engine ────────────────────────────────────────────────────────────────
// `?engine=weir` answers with the toolchain written in Weir (weir.js).
const own = new URLSearchParams(location.search).get("engine") === "weir";
const worker = new Worker(`worker.js${own ? "?engine=weir" : ""}`, { type: "module" });
const pending = new Map();
let nextId = 0;
worker.onmessage = ({ data }) => {
  pending.get(data.id)?.(data);
  pending.delete(data.id);
};
// `req` is a request of playground/src/lib.rs without its files, which are the editor's.
const call = (req) => new Promise((resolve) => {
  const id = nextId++;
  pending.set(id, resolve);
  worker.postMessage({ id, req: { ...req, files: program.files } });
});

// ── Files ─────────────────────────────────────────────────────────────────
// The program: `main.weir` and the module files it `use`s, by path (`util.weir`, `a/b.weir`).
const program = new Program({ [ENTRY]: "" });
let active = ENTRY;
// Per file, the lines a diagnostic's primary position is on, each `err` or, when only warnings
// are there, `warn`.
let errorLines = {};

const MODULE_PATH = /^[a-z_][a-z0-9_]*(\/[a-z_][a-z0-9_]*)*\.weir$/;

// localStorage holds the files any tab saved last, which opening the page with no link starts
// from; sessionStorage this tab's own, which its reload keeps whatever another tab saved since.
function save() {
  const json = JSON.stringify(program.files);
  localStorage.setItem(STORE, json);
  sessionStorage.setItem(STORE, json);
}

function setFiles(fs) {
  program.replace({ [ENTRY]: fs[ENTRY], ...fs });
  active = ENTRY;
  errorLines = {};
  resetTrace();
  showFile();
  save();
  showOutput("", null, "Output");
}

function showFile() {
  code.value = program.files[active];
  renderTabs();
  paint();
}

function switchTo(path) {
  if (!(path in program.files) || path === active) return;
  active = path;
  showFile();
}

function renderTabs() {
  const tabs = $("tabs");
  tabs.innerHTML = "";
  for (const path of Object.keys(program.files)) {
    const t = document.createElement("span");
    const marks = [...(errorLines[path]?.values() ?? [])];
    const mark = marks.includes("err") ? " err" : marks.length ? " warn" : "";
    t.className = "tab" + (path === active ? " active" : "") + mark;
    const open = document.createElement("button");
    open.className = "name";
    open.textContent = path;
    if (path === active) open.setAttribute("aria-current", "true");
    open.onclick = () => switchTo(path);
    t.append(open);
    if (path !== ENTRY) {
      const x = document.createElement("button");
      x.className = "close";
      x.textContent = "×";
      x.title = x.ariaLabel = `Delete ${path}`;
      x.onclick = () => {
        if (!confirm(`Delete ${path}?`)) return;
        program.remove(path);
        if (active === path) active = ENTRY;
        save();
        showFile();
      };
      t.append(x);
    }
    tabs.append(t);
  }
  // A single-file program needs no tab bar beyond the button that adds a file.
  tabs.hidden = Object.keys(program.files).length === 1;
}

$("add-file").onclick = () => {
  let name = prompt("Module file name (`use util;` loads util.weir; `use a::b;` loads a/b.weir):", "util.weir");
  if (!name) return;
  name = name.trim();
  if (!name.endsWith(".weir")) name += ".weir";
  if (!MODULE_PATH.test(name) || name === ENTRY) {
    alert(`\`${name}\` is not a module file name: lowercase identifiers separated by \`/\`, ending in .weir`);
    return;
  }
  if (!(name in program.files)) program.set(name, "");
  active = name;
  save();
  showFile();
  code.focus();
};

// ── Editor ────────────────────────────────────────────────────────────────
// The gutter as last written, rewritten only when its line count or marks change.
let paintedLines = 0;
let paintedMarks = null;

function paint() {
  const src = code.value;
  // A trailing newline needs a visible line after it, or the overlay is one line short.
  $("highlight").innerHTML = highlight(src) + "\n";
  let n = 1;
  for (let i = src.indexOf("\n"); i !== -1; i = src.indexOf("\n", i + 1)) n++;
  const marks = errorLines[active];
  if (n !== paintedLines || marks !== paintedMarks) {
    let g = "";
    for (let i = 1; i <= n; i++) g += marks?.has(i) ? `<span class="${marks.get(i)}">${i}</span>\n` : `${i}\n`;
    $("gutter").innerHTML = g;
    paintedLines = n;
    paintedMarks = marks;
  }
  $("code-wrap").style.height = `${$("highlight").offsetHeight}px`;
}

// The 1-based line and column of UTF-16 offset `off`.
function posOf(src, off) {
  const before = src.slice(0, off);
  const line = before.split("\n").length;
  return { line, col: [...before.slice(before.lastIndexOf("\n") + 1)].length + 1 };
}

// A position of the program, from a diagnostic, an answer or the output; std's files are not
// among the program's, so a position in one is named, not selected.
function select(file, line, col) {
  if (!Object.hasOwn(program.files, file)) {
    $("status").textContent = `${file}:${line}:${col} is not a file of this program`;
    return;
  }
  setPane("code");
  switchTo(file);
  const a = offsetOf(code.value, line, col);
  code.focus();
  code.setSelectionRange(a, a);
  $("editor").scrollTop = Math.max(0, (line - 4) * parseFloat(codeStyle.lineHeight));
}

code.addEventListener("input", () => {
  program.set(active, code.value);
  // Marks, fixes and explored paths are of the text before this edit (`Program.applyFix` would
  // refuse the fixes): the tab bar and the Trace menu are rebuilt only when they showed some.
  if (Object.keys(errorLines).length) {
    errorLines = {};
    renderTabs();
  }
  $("fixes").replaceChildren();
  if ($("trace").length > 2) resetTrace();
  paint();
  save();
});
code.addEventListener("keydown", (e) => {
  hideHover();
  if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) {
    e.preventDefault();
    command("run");
  } else if (e.key === "Tab" && !e.shiftKey) {
    e.preventDefault();
    document.execCommand("insertText", false, "    ");
  } else if (e.key === "Enter") {
    // Keep the current line's indentation, one level more after `{`.
    const s = code.value.slice(0, code.selectionStart);
    const line = s.slice(s.lastIndexOf("\n") + 1);
    const indent = /^ */.exec(line)[0] + (/\{\s*$/.test(line) ? "    " : "");
    e.preventDefault();
    document.execCommand("insertText", false, "\n" + indent);
  }
});

// ── Hover and go to definition ────────────────────────────────────────────
// The editor is monospace and never wraps, so a mouse position is a line and a column.
let charWidth = 0;
function posAt(e) {
  if (!charWidth) {
    const probe = document.createElement("span");
    probe.textContent = "x".repeat(100);
    probe.style.cssText = `font: ${codeStyle.font}; position: absolute; visibility: hidden; white-space: pre`;
    document.body.append(probe);
    charWidth = probe.getBoundingClientRect().width / 100;
    probe.remove();
  }
  const r = $("code-wrap").getBoundingClientRect();
  const line = Math.floor((e.clientY - r.top - parseFloat(codeStyle.paddingTop)) / parseFloat(codeStyle.lineHeight)) + 1;
  const col = Math.floor((e.clientX - r.left - parseFloat(codeStyle.paddingLeft)) / charWidth) + 1;
  if (line < 1 || col < 1) return null;
  // The line's text without splitting the whole program on every mouse move.
  const src = code.value;
  let start = 0;
  for (let k = 1; k < line; k++) {
    start = src.indexOf("\n", start) + 1;
    if (start === 0) return null;
  }
  const end = src.indexOf("\n", start);
  const chars = [...src.slice(start, end === -1 ? undefined : end)];
  if (col > chars.length || !/\S/.test(chars[col - 1])) return null;
  return { line, col };
}

let hoverTimer = 0;
let hoverAt = "";
function hideHover() {
  clearTimeout(hoverTimer);
  hoverAt = "";
  $("hover").hidden = true;
}
code.addEventListener("mousemove", (e) => {
  const p = posAt(e);
  const key = p && `${active}:${p.line}:${p.col}`;
  if (key === hoverAt) return;
  hideHover();
  if (!p || busy) return;
  hoverAt = key;
  hoverTimer = setTimeout(async () => {
    const at = program.edits;
    const r = await call({ cmd: "hover", file: active, ...p });
    if (hoverAt !== key || !program.fresh(at) || r.exit !== 0 || !r.text.trim()) return;
    const box = $("hover");
    box.innerHTML = highlight(r.text.trimEnd());
    box.hidden = false;
    // Clamped to the viewport, above the pointer when there is no room below.
    const below = e.clientY + 16 + box.offsetHeight <= innerHeight;
    box.style.left = `${Math.max(8, Math.min(e.clientX + 12, innerWidth - box.offsetWidth - 8))}px`;
    box.style.top = `${Math.max(8, below ? e.clientY + 16 : e.clientY - 8 - box.offsetHeight)}px`;
  }, 450);
});
code.addEventListener("mouseleave", hideHover);
$("editor").addEventListener("scroll", hideHover);

code.addEventListener("mousedown", async (e) => {
  if (!(e.ctrlKey || e.metaKey)) return;
  const p = posAt(e);
  if (!p) return;
  e.preventDefault();
  hideHover();
  const at = program.edits;
  const r = await call({ cmd: "definition", file: active, ...p });
  if (!program.fresh(at)) return;
  $("status").textContent = r.exit === 0 ? "" : "no declaration here";
  if (r.exit === 0) select(r.file, r.line, r.col);
});

// ── Panes ─────────────────────────────────────────────────────────────────
// A phone shows one of the lesson, the code and the output (style.css); wider screens show all three.
function setPane(pane) {
  document.body.dataset.pane = pane;
  for (const b of $("panes").children) b.setAttribute("aria-pressed", b.dataset.pane === pane);
  // A hidden editor measures zero height, so its overlay is sized again once shown.
  if (pane === "code") paint();
}
for (const b of $("panes").children) b.onclick = () => setPane(b.dataset.pane);

// ── Output ────────────────────────────────────────────────────────────────
const POS = /((?:[\w-]+\/)*[\w-]+\.weir):(\d+):(\d+)/g;

// `html`, when given, is `text` already rendered (highlighted code).
function showOutput(text, exit, title, { steps = false, html = null } = {}) {
  $("output-title").textContent = title;
  const v = $("verdict");
  v.textContent = exit === null ? "" : exit === 0 ? "ok" : exit === -1 ? "engine error" : `exit ${exit}`;
  v.className = exit === null ? "" : exit === 0 ? "ok" : "bad";
  if (html === null) {
    html = escape(text).replace(POS, '<a class="pos" href="#" data-file="$1" data-line="$2" data-col="$3">$&</a>');
    // A traced step names a position in the entry file without its name.
    if (steps) html = html.replace(/^(\s*\d+ )(\d+):(\d+)/gm, `$1<a class="pos" href="#" data-file="${ENTRY}" data-line="$2" data-col="$3">$2:$3</a>`);
    html = html
      .replace(/(error\[[A-Z]-[\w-]+\])/g, '<span class="error">$1</span>')
      .replace(/(warning\[[A-Z]-[\w-]+\])/g, '<span class="warning">$1</span>')
      .replace(/(violation\[[\w-]+\])/g, '<span class="error">$1</span>')
      .replace(/^((?:note|help): )/gm, '<span class="note">$1</span>');
  }
  $("output").innerHTML = html;
  $("fixes").replaceChildren();
}

// A position is a link, so the keyboard reaches it; following it selects, never navigates.
$("output").addEventListener("click", (e) => {
  const a = e.target.closest("a.pos");
  if (!a) return;
  e.preventDefault();
  select(a.dataset.file, +a.dataset.line, +a.dataset.col);
});

// `diagnostics` are of the program at edit count `at`.
function showFixes(diagnostics, at) {
  const box = $("fixes");
  for (const d of diagnostics) {
    for (const fix of d.fixes ?? []) {
      const b = document.createElement("button");
      b.textContent = `Fix: ${fix.title}`;
      b.title = `${d.code} at ${d.primary.file}:${d.primary.line} (${fix.class})`;
      b.onclick = () => applyFix(fix, at);
      box.append(b);
    }
  }
}

function applyFix(fix, at) {
  if (!program.applyFix(fix, at)) {
    $("status").textContent = "the program changed since this fix was offered";
    return;
  }
  $("fixes").innerHTML = "";
  errorLines = {};
  save();
  showFile();
  command("check");
}

// ── Commands ──────────────────────────────────────────────────────────────
const TITLES = {
  run: "weir run", explore: "weir explore", trace: "weir run --trace-steps", check: "weir check",
  explain: "weir check --explain", interface: "weir interface", elaborate: "weir elaborate (Core W)",
  llvm: "weir build --emit-llvm", fmt: "weir fmt",
};
const CONTROLS = Object.keys(TITLES);
const RUNS = new Set(["run", "explore", "trace"]);
let busy = false;

// The paths the last exploration found, replayable from the Trace menu. An option's value is the
// path's answers, `{ coins, pauses, weak }`, as the engine's trace request takes them.
function resetTrace() {
  const t = $("trace");
  t.innerHTML = '<option value="">Trace…</option><option value=\'{"coins":[],"pauses":[],"weak":[]}\'>default path</option>';
  t.disabled = busy;
}

function fillTrace(paths) {
  resetTrace();
  for (const p of paths) {
    const o = document.createElement("option");
    const pauses = p.pauses ?? [];
    const weak = p.weak ?? [];
    o.value = JSON.stringify({ coins: p.coins, pauses, weak });
    // The path as `weir explore` prints it after `coin:`: the indices of its `true` answers, then
    // those of its pauses after a `p` (systems.md §21.17), then its weak-memory answers after a
    // `w` (docs/core.md §4).
    const trues = (a, pre) => a.flatMap((c, i) => (c ? [`${pre}${i}`] : []));
    const items = [...trues(p.coins, ""), ...trues(pauses, "p"), ...trues(weak, "w")];
    o.textContent = `${p.label}  [${items.length ? items.join(",") : "(none)"}]`;
    $("trace").append(o);
  }
}

async function command(cmd, extra = {}) {
  if (busy) return;
  busy = true;
  hideHover();
  for (const id of CONTROLS) $(id).disabled = true;
  $("status").textContent = "working…";
  const t0 = performance.now();
  const req = { cmd, ...extra };
  if (RUNS.has(cmd)) req.unchecked = $("unchecked").checked;
  if (cmd === "fmt") req.file = active;
  if (cmd === "explain") Object.assign(req, { file: active, ...posOf(code.value, code.selectionStart) });
  let title = TITLES[cmd] + (req.unchecked ? " --unchecked" : "");
  if (cmd === "explain") title += ` ${req.line} (${active})`;
  // The editor stays editable while the engine works: what the answer says of positions applies
  // only if the program is still the one sent.
  const at = program.edits;
  const sent = program.files[req.file];
  try {
    const r = await call(req);
    const formatted = cmd === "fmt" && r.exit === 0;
    if (formatted) {
      if (program.formatted(req.file, sent, r.text)) {
        if (r.text !== sent) {
          save();
          if (req.file === active) code.value = r.text;
        }
        showOutput(r.text === sent ? "already formatted" : `formatted ${req.file}`, 0, title);
      } else {
        showOutput(`${req.file} changed while it was formatted; formatting not applied`, null, title);
      }
    } else if ((cmd === "elaborate" || cmd === "interface") && r.exit === 0) {
      showOutput(r.text, 0, title, { html: highlight(r.text) });
    } else {
      showOutput(r.text, r.exit, title, { steps: cmd === "trace" });
    }
    // A formatted file's answer carries no diagnostics, so it clears what an older check marked.
    const fresh = formatted || program.fresh(at);
    if (fresh) {
      if (cmd === "explore" && r.paths) fillTrace(r.paths);
      errorLines = gutterMarks(r.diagnostics);
      showFixes(r.diagnostics, program.edits);
    }
    renderTabs();
    paint();
    if (!formatted) setPane("output");
    $("status").textContent = `${Math.round(performance.now() - t0)} ms` + (fresh ? "" : " (the program changed since: positions not shown)");
  } finally {
    busy = false;
    for (const id of CONTROLS) $(id).disabled = false;
  }
}
for (const cmd of CONTROLS) if (cmd !== "trace") $(cmd).onclick = () => command(cmd);
$("trace").onchange = (e) => {
  const v = e.target.value;
  e.target.value = "";
  if (v) command("trace", JSON.parse(v));
};

// ── Examples and sharing ──────────────────────────────────────────────────
// An option's `data-modules` names the module files beside its main file, loaded as tabs.
$("examples").onchange = async (e) => {
  const name = e.target.value;
  const modules = e.target.selectedOptions[0]?.dataset.modules?.split(" ") ?? [];
  e.target.value = "";
  if (!name) return;
  const dir = name.slice(0, name.lastIndexOf("/") + 1);
  const paths = [name, ...modules.map((m) => dir + m)];
  const texts = await Promise.all(paths.map(async (path) => {
    const r = await fetch(`examples/${path}`);
    return r.ok ? r.text() : null;
  }));
  const missing = paths.filter((_, i) => texts[i] === null);
  if (missing.length) {
    $("status").textContent = `examples/${missing.join(", ")} did not load`;
    return;
  }
  setFiles(Object.fromEntries([ENTRY, ...modules].map((path, i) => [path, texts[i]])));
  lessonHash();
  setPane("code");
};

const pipe = async (bytes, stream) => new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer());
const deflate = (s) => pipe(new TextEncoder().encode(s), new CompressionStream("deflate-raw"));
const inflate = async (bytes) => new TextDecoder().decode(await pipe(bytes, new DecompressionStream("deflate-raw")));
const LINK = /^#(s|code|files)=(.*)$/;

// Share stores the program's files with playground/api.js and links to `#s=<name>`. Where that
// fails (a static server, the Worker down), the link carries the program: `#code=` a one-file
// program's text, `#files=` the files' JSON.
$("share").onclick = async () => {
  const fs = program.files;
  const json = JSON.stringify(fs);
  let hash;
  let note = "";
  try {
    const r = await fetch("/api/share", { method: "POST", body: await deflate(json) });
    if (!r.ok) throw new Error(`${r.status}`);
    hash = `s=${(await r.text()).trim()}`;
  } catch {
    const single = Object.keys(fs).length === 1;
    hash = single ? `code=${b64url(await deflate(fs[ENTRY]))}` : `files=${b64url(await deflate(json))}`;
    note = " (a long one: the program could not be stored)";
  }
  const url = `${location.origin}${location.pathname}#${hash}`;
  history.replaceState(null, "", url);
  try {
    await navigator.clipboard.writeText(url);
    $("status").textContent = `link copied${note}`;
  } catch {
    $("status").textContent = `link in the address bar${note}`;
  }
};

// `fs` if it is a program's files, `main.weir` and module paths each mapped to a text.
function asFiles(fs) {
  const ok = typeof fs?.[ENTRY] === "string" &&
    Object.entries(fs).every(([path, text]) => typeof text === "string" && (path === ENTRY || MODULE_PATH.test(path)));
  if (!ok) throw new Error("it holds no program's files");
  return fs;
}

// The files a share link names; throws, saying why, on a link that does not open.
async function linked(kind, value) {
  if (kind === "code") return { [ENTRY]: await inflate(unb64url(value)) };
  if (kind === "files") return asFiles(JSON.parse(await inflate(unb64url(value))));
  if (!NAME.test(value)) throw new Error("not a share name");
  const r = await fetch(`/api/share/${value}`);
  if (!r.ok) throw new Error((await r.text()).trim());
  const bytes = new Uint8Array(await r.arrayBuffer());
  if (!names(value, bytes)) throw new Error("the stored program is not the one this link names");
  return asFiles(JSON.parse(await inflate(bytes)));
}

// ── Tutorial ──────────────────────────────────────────────────────────────
let lessons = [];
let current = 0;

// Once the editor holds a program other than a link's, the hash names the lesson shown.
const lessonHash = () => history.replaceState(null, "", `#lesson=${current}`);

function showLesson(i, { load = true } = {}) {
  // Without tutorial.md (its fetch failed) there is no lesson to show or load.
  if (!lessons.length) return false;
  current = Math.max(0, Math.min(lessons.length - 1, i));
  const l = lessons[current];
  $("lesson").value = current;
  $("lesson-body").innerHTML = `<h2>${escape(l.title)}</h2>${l.html}`;
  $("lesson-body").scrollTop = 0;
  $("prev").disabled = current === 0;
  $("next").disabled = current === lessons.length - 1;
  const loads = load && l.programs.length > 0;
  if (loads) setFiles(l.programs[0]);
  if (loads || !LINK.test(location.hash)) lessonHash();
  return loads;
}

$("lesson-body").addEventListener("click", (e) => {
  const b = e.target.closest("button.load");
  if (b) {
    setFiles(lessons[current].programs[+b.dataset.program]);
    lessonHash();
    setPane("code");
  }
});
$("lesson").onchange = (e) => showLesson(+e.target.value);
$("prev").onclick = () => showLesson(current - 1);
$("next").onclick = () => showLesson(current + 1);

function saved(storage) {
  try {
    return asFiles(JSON.parse(storage.getItem(STORE)));
  } catch {
    return null;
  }
}

async function start() {
  const r = await fetch("tutorial.md").catch(() => null);
  if (r?.ok) {
    lessons = parseLessons(await r.text());
    lessons[0].title = "Introduction";
    $("lesson").innerHTML = lessons.map((l, i) => `<option value="${i}">${escape(l.title)}</option>`).join("");
  } else {
    $("lesson-body").textContent = `tutorial.md did not load (${r ? `HTTP ${r.status}` : "no answer"}): run \`just playground\``;
  }
  await route({ restore: true });
  // The answer is unused: the engine compiles what a run calls and keeps the program's analysis,
  // so the first Run of the opening program pays neither.
  call({ cmd: "run" });
}

// Opens what the URL's hash names: a share link or a lesson, with its first program. Opening the
// page (`restore`) without either starts from the files last saved in any tab; a reload keeps
// this tab's own, edits included, under whatever hash it shows.
async function route({ restore = false } = {}) {
  const h = location.hash;
  const link = LINK.exec(h);
  const lesson = /^#lesson=(\d+)$/.exec(h);
  const kept = restore && performance.getEntriesByType("navigation")[0]?.type === "reload" ? saved(sessionStorage) : null;
  if (link && !kept) {
    setPane("code");
    showLesson(0, { load: false });
    try {
      setFiles(await linked(link[1], link[2]));
    } catch (e) {
      setFiles({ [ENTRY]: `// this share link did not open: ${e.message}\n` });
    }
    return;
  }
  if (!link && !lesson && !restore) return;
  setPane(link ? "code" : "lesson");
  if (!showLesson(lesson ? +lesson[1] : 0, { load: !kept }) && restore) {
    setFiles(kept ?? saved(localStorage) ?? lessons[1]?.programs[0] ?? { [ENTRY]: "" });
  }
}
window.addEventListener("resize", () => {
  charWidth = 0;
  paint();
});
// A lesson or share link pasted into an open page.
window.addEventListener("hashchange", () => route());
start();
