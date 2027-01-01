// Surface and Core W highlighting: one regex pass over the text, word lists as in
// editors/nvim/syntax/weir.vim (tests/spec.rs `highlighters_agree` holds the two equal and
// covering the grammars' keywords).

const words = (s) => new Set(s.split(/\s+/));
const KEYWORD = words(
  "effect limit struct enum fn extern export static thread thread_local cold link handler trait impl type use as op drop finally cont for pub in is const canon comptime dyn test builtin inline " +
  "if else match loop while let with requires ensures where uninit return break continue resume cancel destroy discard forget new " +
  "shield within unsafe par on_abort wrapping move self Self",
);
const KIND = words("tail fallible raise terminal linear once");
const MODIFIER = words(
  "destruct copy fix affine shared strict cross region portable drops held keep names only except ground edges mut row reflect reserve any unpinned quiet " +
  "local terminates movable migrates invariant out inside captures default align owned from model always never heap home caller ct",
);
const TYPE = words(
  "Unit Int Bool Str Bytes Cont Queue Box Ref Ptr Mem Slice Gen Rc Arc Arena Tracked Pool Waker Fd Group Atomic Mutex Slots Simd Mask Array Fn FnMut " +
  "char i8 i16 i32 i64 isize u8 u16 u32 u64 usize f32 f64",
);
const CONSTANT = words(
  "true false Some None Ok Err Relaxed Acquire Release AcqRel SeqCst",
);

const TOKEN = new RegExp(
  [
    String.raw`(?<comment>\/\/[^\n]*|\/\*[\s\S]*?\*\/)`,
    String.raw`(?<interp>\bf")`,
    String.raw`(?<string>"(?:\\[\s\S]|[^"\\])*"?)`,
    String.raw`(?<byte>b?'(?:\\u\{[0-9A-Fa-f]{1,6}\}|\\x[0-9A-Fa-f]{2}|\\.|[^\\'\n])'|\bb"(?:\\[\s\S]|[^"\\])*"?)`,
    String.raw`(?<attr>#\[[^\]\n]*\]?)`,
    String.raw`(?<label>'[A-Za-z_]\w*)`,
    String.raw`(?<hole>(?<!\?)\?[A-Za-z_]\w*)`,
    String.raw`(?<number>\b(?:0x[0-9A-Fa-f_]+|0o[0-7_]+|0b[01_]+|\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d[\d_]*)?)(?:[iu](?:8|16|32|64|size)|f32|f64)?\b)`,
    // Core W's raw identifier `r#if`: a name, whatever the word.
    String.raw`(?<raw>\br#[A-Za-z_]\w*)`,
    String.raw`(?<word>[A-Za-z_]\w*)`,
  ].join("|"),
  "g",
);

export function escape(s) {
  return s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
}

function wordClass(w, rest) {
  if (KEYWORD.has(w)) return "kw";
  if (KIND.has(w)) return "kind";
  if (MODIFIER.has(w)) return "mod";
  if (CONSTANT.has(w)) return "const";
  if (TYPE.has(w) || /^[A-Z]/.test(w)) return "ty";
  // `f(…)`, `f::<T>(…)` and `f[cap](…)`, a call handed its capabilities; `xs[0]` indexes.
  if (/^\s*(?:::<[^>]*>)?\s*(?:\[[^\]\n]*\]\s*)?\(/.test(rest)) return "call";
  return null;
}

// The interpolated literal `f"…{e}…"` (surface.md §2) starting at `at`: its text as a string,
// each hole's expression highlighted as code; and the index past it (at the line's end when it is
// unterminated, where the lexer stops). `{{`, `}}` and escapes (`\u{…}` too) are text.
function interp(src, at) {
  const str = (a, b) => (b > a ? `<span class="str">${escape(src.slice(a, b))}</span>` : "");
  let out = "";
  let text = at;
  let i = at + 2;
  while (i < src.length && src[i] !== "\n") {
    const c = src[i];
    if (c === "\\") {
      const close = src[i + 1] === "u" && src[i + 2] === "{" ? src.indexOf("}", i) : -1;
      i = close > i && !src.slice(i, close).includes("\n") ? close + 1 : i + 2;
    } else if ((c === "{" || c === "}") && src[i + 1] === c) {
      i += 2;
    } else if (c === '"') {
      return [out + str(text, i + 1), i + 1];
    } else if (c === "{") {
      out += str(text, i + 1);
      const hole = i + 1;
      let depth = 0;
      for (i = hole; i < src.length && src[i] !== "\n"; i++) {
        if (src[i] === '"') {
          for (i++; i < src.length && src[i] !== '"' && src[i] !== "\n"; i++) if (src[i] === "\\") i++;
        } else if (src[i] === "{") depth++;
        else if (src[i] === "}" && depth-- === 0) break;
      }
      // A format specification ends the hole (surface.md §2): a `:` that is not `::`, to the `}`.
      const body = src.slice(hole, i);
      const spec = /(?<!:):(?:[^:{}"()[\]][^{}"()[\]]*)?$/.exec(body);
      const code = spec ? spec.index : body.length;
      out += highlight(body.slice(0, code)) + str(hole + code, i);
      text = i;
      if (src[i] === "}") i++;
    } else {
      i++;
    }
  }
  return [out + str(text, i), i];
}

// `src` as HTML with token classes; the text content is exactly `src`.
export function highlight(src) {
  const token = new RegExp(TOKEN.source, "g");
  let out = "";
  let last = 0;
  for (let m = token.exec(src); m; m = token.exec(src)) {
    out += escape(src.slice(last, m.index));
    const g = m.groups;
    if (g.interp) {
      const [html, end] = interp(src, m.index);
      out += html;
      last = token.lastIndex = end;
      continue;
    }
    last = m.index + m[0].length;
    const cls = g.comment ? "com"
      : g.string || g.byte ? "str"
      : g.attr ? "attr"
      : g.label || g.hole ? "label"
      : g.number ? "num"
      : g.raw ? null
      : wordClass(g.word, src.slice(last, last + 64));
    out += cls ? `<span class="${cls}">${escape(m[0])}</span>` : escape(m[0]);
  }
  return out + escape(src.slice(last));
}
