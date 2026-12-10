// The program the editor holds, apart from the page so node can test it (playground/state.test.mjs):
// its files by path and a count of the edits made to them. An engine answer is about the files as
// they were when its request went out, so the positions and edits it carries apply only while the
// count is what it was then (`fresh`); an answer that arrives after an edit is shown, never applied.

export class Program {
  constructor(files) {
    this.files = files;
    this.edits = 0;
  }

  fresh(at) {
    return at === this.edits;
  }

  set(path, text) {
    this.files[path] = text;
    this.edits++;
  }

  remove(path) {
    delete this.files[path];
    this.edits++;
  }

  replace(files) {
    this.files = files;
    this.edits++;
  }

  // A fix's edits, from the diagnostics of the program as it was at edit count `at`: applied, each
  // file's back to front so earlier offsets stay valid, only while the program is unchanged since,
  // so a second click of the same fix or a fix of an older check edits nothing. Whether it applied.
  applyFix(fix, at) {
    if (!this.fresh(at)) return false;
    for (const file of new Set(fix.edits.map((e) => e.location.file))) {
      const src = this.files[file];
      if (src === undefined) continue;
      const edits = fix.edits.filter((e) => e.location.file === file).map((e) => ({
        a: offsetOf(src, e.location.line, e.location.col),
        b: offsetOf(src, e.location.end_line, e.location.end_col),
        text: e.new_text,
      })).sort((x, y) => y.a - x.a);
      let out = src;
      for (const e of edits) out = out.slice(0, e.a) + e.text + out.slice(e.b);
      this.files[file] = out;
    }
    this.edits++;
    return true;
  }

  // `text`, the formatting of `sent`, `path`'s text when the request went out: replaces it unless
  // `path` was edited, deleted or replaced since (whichever tab is active now). Whether it applied.
  formatted(path, sent, text) {
    if (this.files[path] !== sent) return false;
    if (text !== sent) this.set(path, text);
    return true;
  }
}

// Diagnostic positions are 1-based lines and 1-based columns in Unicode characters.
export function offsetOf(src, line, col) {
  const lines = src.split("\n");
  let off = 0;
  for (let i = 0; i < Math.min(line - 1, lines.length); i++) off += lines[i].length + 1;
  const l = lines[line - 1] ?? "";
  return off + [...l].slice(0, col - 1).join("").length;
}

// The gutter's marks of a check's diagnostics: per file, each line a diagnostic starts on,
// "err" over "warn". An S-Cap's notes are the other uses of the capability its error is
// reported once for (docs/surface.md §12), so each of their lines is marked as the error's.
export function gutterMarks(diagnostics) {
  const marks = {};
  const mark = (at, kind) => {
    const lines = (marks[at.file] ??= new Map());
    if (lines.get(at.line) !== "err") lines.set(at.line, kind);
  };
  for (const d of diagnostics) {
    const kind = d.severity === "warning" ? "warn" : "err";
    mark(d.primary, kind);
    if (d.code === "S-Cap") for (const n of d.notes) mark(n.location, kind);
  }
  return marks;
}
