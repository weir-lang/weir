//! The text layouts of diagnostics (`--format human|short`, docs/commands.md "weir check"): pure
//! functions from the diagnostics and the sources they point into to the text `weir` prints on
//! stderr, so the CLI, the tests and the playground print alike.

use std::collections::HashMap;
use std::sync::LazyLock;

use super::{Code, Diagnostic, Fix, Location};
use crate::check::Rule;
use crate::syntax::{FileId, SourceMap, decode_bytes};

/// The column prose wraps at and a long source line is windowed to: a constant, never the
/// terminal's width, so a pipe, a test and a terminal print the same text.
pub const WIDTH: usize = 100;

/// The columns a windowed line keeps before its span starts.
const CONTEXT: usize = 16;

/// The columns a tab takes in a shown source line.
const TAB: usize = 4;

/// A span over more lines than this shows its first and its last line only.
const SHOWN_LINES: u32 = 3;

/// What marks a cut: an elided run of lines, or a windowed line's cut ends.
const CUT: &str = "...";

/// How diagnostics are printed as text (`--format human|short`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// Per diagnostic a header, the source lines of its span with carets under it, the rest of
    /// its message, each note with its own excerpt and each fix with its line as edited; a blank
    /// line between two.
    Human,
    /// One line per diagnostic, then one per note and per fix: [`Diagnostic::short`].
    Short,
}

/// `ds` as `layout` prints them, the positions read in `sm`; a location in a file `sm` does not
/// hold (a manifest, a committed `.iface`) is shown without its source. In `human` every
/// diagnostic ends with a blank line, so output from separate calls separates as one call's does.
pub fn render(ds: &[Diagnostic], layout: Layout, sm: &SourceMap) -> String {
    let mut out = String::new();
    let mut lines = Lines {
        sm,
        shown: HashMap::new(),
    };
    for d in ds {
        match layout {
            Layout::Short => out.push_str(&d.short()),
            Layout::Human => human(d, &mut lines, &mut out),
        }
        out.push('\n');
    }
    out
}

/// The words a head made of code spans and these alone uses to name a thing: such a head says
/// nothing of it (`` `add_proved` ``, `` `model` handler `GetSim` ``), so no sentence ends there.
const NAMING: &[&str] = &[
    "bound",
    "capability",
    "const",
    "effect",
    "enum",
    "extern",
    "field",
    "fn",
    "function",
    "handler",
    "impl",
    "item",
    "limit",
    "local",
    "method",
    "module",
    "op",
    "parameter",
    "region",
    "row",
    "struct",
    "trait",
    "type",
    "variant",
];

/// The first sentence of `message` and what follows its end, or `message` whole when it is one
/// sentence. A sentence ends at the first `. `, `; ` or `: ` with text after it, outside
/// backticks and brackets (`()`, `[]`, `{}`), whose head (all before it) holds, outside
/// backticks, a word (a run of ASCII letters) that is not in `NAMING`: a code span or a
/// parenthesis never ends a sentence, and a head that only names a thing is never one. With a
/// rest, `message` is the head, the two characters of the end, then the rest.
pub fn split_headline(message: &str) -> (&str, Option<&str>) {
    let b = message.as_bytes();
    let (mut depth, mut code) = (0usize, false);
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'`' => code = !code,
            _ if code => {}
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'.' | b';' | b':'
                if depth == 0
                    && b.get(i + 1) == Some(&b' ')
                    && i + 2 < b.len()
                    && predicates(&message[..i]) =>
            {
                return (&message[..i], Some(&message[i + 2..]));
            }
            _ => {}
        }
    }
    (message, None)
}

/// Whether `head` says something: it holds, outside backticks, a word not in `NAMING`.
fn predicates(head: &str) -> bool {
    (head.split('`').step_by(2))
        .flat_map(|prose| prose.split(|c: char| !c.is_ascii_alphabetic()))
        .any(|w| !w.is_empty() && !NAMING.contains(&w))
}

impl Diagnostic {
    /// The fixes the text layouts print: the R-Edge and W-ExplicitDrop guards are not printed,
    /// each picks a cleanup policy, and the JSON and the editor list the alternatives.
    fn printed_fixes(&self) -> &[Fix] {
        match self.code {
            Code::Check(Rule::Edge | Rule::ExplicitDrop) => &[],
            _ => &self.fixes,
        }
    }

    /// The `short` layout: `file:line:col: error[RULE]: message` (`warning[RULE]` for a
    /// warning), then each note on its line, `file:line:col: note: message`, then each fix,
    /// `file:line:col: help: title`, where its first edit goes.
    pub fn short(&self) -> String {
        let at = |l: &Location| format!("{}:{}:{}", l.file, l.line, l.col);
        let mut text = format!(
            "{}: {}[{}]: {}",
            at(&self.primary),
            self.severity.name(),
            self.code.name(),
            self.message
        );
        for n in &self.notes {
            text += &format!("\n{}: note: {}", at(&n.location), n.message);
        }
        for f in self.printed_fixes() {
            let l = f.edits.first().map_or(&self.primary, |e| &e.location);
            text += &format!("\n{}: help: {}", at(l), f.title);
        }
        text
    }
}

/// How a fix's edit changes its line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
    /// Text where there was none: `+` under it.
    Insert,
    /// Text in place of other text: `~` under it.
    Replace,
    /// Text taken out, which nothing marks.
    Delete,
}

/// A fix's one single-line edit applied to its line.
struct Edited<'a> {
    at: &'a Location,
    line: String,
    /// The chars of `line` the new text spans.
    from: usize,
    to: usize,
    change: Change,
}

/// `fix` applied to its line, when it is one edit within one line of a file `sm` holds.
fn edited<'a>(fix: &'a Fix, sm: &SourceMap) -> Option<Edited<'a>> {
    let [e] = fix.edits.as_slice() else {
        return None;
    };
    let at = &e.location;
    if at.line != at.end_line || e.new_text.contains('\n') {
        return None;
    }
    let text = source_line(sm, at, at.line)?;
    let byte = |col: u32| {
        (text.char_indices())
            .nth(col.saturating_sub(1) as usize)
            .map_or(text.len(), |(i, _)| i)
    };
    let (lo, hi) = (byte(at.col), byte(at.end_col.max(at.col)));
    let from = text[..lo].chars().count();
    let change = match (lo == hi, e.new_text.is_empty()) {
        (_, true) => Change::Delete,
        (true, false) => Change::Insert,
        (false, false) => Change::Replace,
    };
    Some(Edited {
        at,
        line: [&text[..lo], &e.new_text, &text[hi..]].concat(),
        from,
        to: from + e.new_text.chars().count(),
        change,
    })
}

/// Line `n` of the file `at` is in, without its line end; `None` when `sm` does not hold it.
fn source_line<'s>(sm: &'s SourceMap, at: &Location, n: u32) -> Option<&'s str> {
    let line = sm.slice(sm.line(at.file_id, n)?)?;
    // A location names its file by id and by name: a file `sm` holds under another name is not it.
    (sm.name(at.file_id) == at.file).then(|| line.strip_suffix('\r').unwrap_or(line))
}

/// The source lines one `render` has shown, each measured once: diagnostics sharing a long line
/// cost one pass over it, not one each.
struct Lines<'s> {
    sm: &'s SourceMap,
    shown: HashMap<(FileId, u32), Shown<'s>>,
}

impl<'s> Lines<'s> {
    /// Line `n` of the file `at` is in, measured; `None` when the source map does not hold it.
    fn get(&mut self, at: &Location, n: u32) -> Option<&Shown<'s>> {
        let text = source_line(self.sm, at, n)?;
        let key = (at.file_id, n);
        Some(self.shown.entry(key).or_insert_with(|| Shown::of(text)))
    }
}

/// The `human` layout of `d` onto `out`.
fn human(d: &Diagnostic, lines: &mut Lines, out: &mut String) {
    let fixes = d.printed_fixes();
    let edits: Vec<Option<Edited>> = fixes.iter().map(|f| edited(f, lines.sm)).collect();
    let last = (d.notes.iter().map(|n| n.location.end_line))
        .chain(edits.iter().flatten().map(|e| e.at.line))
        .fold(d.primary.end_line, u32::max);
    let g = Gutter {
        digits: last.to_string().len(),
    };
    let label = format!("{}[{}]", d.severity.name(), d.code.name());
    let (head, rest) = match label.len() + 2 + text_width(&d.message) > WIDTH {
        true => split_headline(&d.message),
        false => (d.message.as_str(), None),
    };
    heading(out, &label, head);
    g.arrow(out, &d.primary);
    g.excerpt(out, lines, &d.primary);
    if let Some(rest) = rest {
        let pad = " ".repeat(g.digits + 1);
        wrap(out, &format!("{pad}= "), &format!("{pad}  "), rest);
    }
    for n in &d.notes {
        heading(out, "note", &n.message);
        g.arrow(out, &n.location);
        g.excerpt(out, lines, &n.location);
    }
    for (f, e) in fixes.iter().zip(&edits) {
        heading(out, "help", &f.title);
        let Some(e) = e else { continue };
        if (e.at.file_id, &e.at.file) != (d.primary.file_id, &d.primary.file) {
            g.arrow(out, e.at);
        }
        g.blank(out);
        let shown = Shown::of(&e.line);
        match e.change {
            Change::Insert => g.row(out, e.at.line, &shown, e.from, Some(e.to), '+'),
            Change::Replace => g.row(out, e.at.line, &shown, e.from, Some(e.to), '~'),
            Change::Delete => g.plain(out, e.at.line, &shown),
        }
    }
}

/// `label: text`, wrapped under its text's start.
fn heading(out: &mut String, label: &str, text: &str) {
    let next = " ".repeat(label.len() + 2);
    wrap(out, &format!("{label}: "), &next, text);
}

/// `text` wrapped at `WIDTH`, its first line after `first` and each other after `next`, each
/// ended by a newline: words break at spaces outside backticks, so a code span stays whole.
fn wrap(out: &mut String, first: &str, next: &str, text: &str) {
    for (k, para) in text.split('\n').enumerate() {
        let lead = if k == 0 { first } else { next };
        out.push_str(lead);
        let (mut used, mut empty) = (text_width(lead), true);
        for word in words(para) {
            let w = text_width(word);
            if !empty && used + 1 + w > WIDTH {
                out.push('\n');
                out.push_str(next);
                (used, empty) = (text_width(next), true);
            }
            if !empty {
                out.push(' ');
                used += 1;
            }
            push_shown(out, word);
            (used, empty) = (used + w, false);
        }
        out.push('\n');
    }
}

/// `text` onto `out` as a shown line shows it: a control char, and a bidirectional control a
/// terminal would reorder the line by, as U+FFFD.
fn push_shown(out: &mut String, text: &str) {
    for c in text.chars() {
        out.push(if hidden(c) { '\u{FFFD}' } else { c });
    }
}

/// Whether `c` is shown as U+FFFD: a control char, or a bidirectional control (U+200E, U+200F,
/// U+202A to U+202E, U+2066 to U+2069), which would make a terminal draw the line in another
/// order than its carets count.
fn hidden(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}')
}

/// The words of `text`: its runs between spaces outside backticks.
fn words(text: &str) -> impl Iterator<Item = &str> {
    let mut code = false;
    text.split(move |c: char| {
        code ^= c == '`';
        c == ' ' && !code
    })
    .filter(|w| !w.is_empty())
}

/// The line-number column of one diagnostic's excerpts: as wide as its largest line number.
struct Gutter {
    digits: usize,
}

impl Gutter {
    /// `--> file:line:col`, under the gutter.
    fn arrow(&self, out: &mut String, at: &Location) {
        let pad = " ".repeat(self.digits);
        out.push_str(&format!("{pad}--> {}:{}:{}\n", at.file, at.line, at.col));
    }

    /// The gutter with no line.
    fn blank(&self, out: &mut String) {
        out.push_str(&" ".repeat(self.digits + 1));
        out.push_str("|\n");
    }

    /// The source lines of `at` with carets under its span, if the source map holds them: its
    /// first and last line when it spans more than `SHOWN_LINES`, the lines between elided.
    fn excerpt(&self, out: &mut String, lines: &mut Lines, at: &Location) {
        if at.line == 0 {
            return;
        }
        // A span that ends at column 1 ends with the line before.
        let (last, end) = match at.end_line > at.line && at.end_col <= 1 {
            true => (at.end_line - 1, None),
            false => (
                at.end_line.max(at.line),
                Some(at.end_col.saturating_sub(1) as usize),
            ),
        };
        let from = at.col.saturating_sub(1) as usize;
        let Some(first) = lines.get(at, at.line) else {
            return;
        };
        self.blank(out);
        if last == at.line {
            let to = end.map(|e| e.max(from));
            return self.row(out, at.line, first, from, to, '^');
        }
        self.row(out, at.line, first, from, None, '^');
        let none = Shown::of("");
        if last - at.line + 1 > SHOWN_LINES {
            out.push_str(CUT);
            out.push('\n');
        } else {
            for n in at.line + 1..last {
                self.plain(out, n, lines.get(at, n).unwrap_or(&none));
            }
        }
        let shown = lines.get(at, last).unwrap_or(&none);
        let indent = shown.indent();
        let to = end.unwrap_or(usize::MAX);
        self.row(out, last, shown, indent.min(to), end, '^');
    }

    /// Line `n`, `shown`, without marks.
    fn plain(&self, out: &mut String, n: u32, shown: &Shown) {
        let (start, end) = shown.window(self.digits, 0);
        shown.write(out, n, self.digits, start, end);
    }

    /// Line `n`, `shown`, with `mark` under chars `from..to` (to the line's end when `to` is
    /// `None`), at least one, windowed around `from` when the line is wider than the page.
    fn row(
        &self,
        out: &mut String,
        n: u32,
        shown: &Shown,
        from: usize,
        to: Option<usize>,
        mark: char,
    ) {
        let (start, end) = shown.window(self.digits, shown.col(from));
        let (lo, hi) = (shown.col(from), shown.col(to.unwrap_or(usize::MAX)));
        shown.write(out, n, self.digits, start, end);
        let left = shown.col(start);
        let right = end.map_or(usize::MAX, |e| shown.col(e));
        let offset = lo - left + if start > 0 { CUT.len() } else { 0 };
        let marks = hi.min(right).saturating_sub(lo).max(1);
        out.push_str(&" ".repeat(self.digits + 1));
        out.push_str("| ");
        out.push_str(&" ".repeat(offset));
        out.extend(std::iter::repeat_n(mark, marks));
        out.push('\n');
    }
}

/// A source line as shown: each char's display width (a tab as `TAB` spaces, a hidden char as
/// U+FFFD), and the column and byte where each starts.
struct Shown<'a> {
    text: &'a str,
    /// `cols[i]`: the column char `i` starts at; the last entry, the line's width.
    cols: Vec<usize>,
    /// `bytes[i]`: the byte of `text` char `i` starts at; the last entry, its length.
    bytes: Vec<usize>,
}

impl<'a> Shown<'a> {
    fn of(text: &'a str) -> Shown<'a> {
        let mut cols = Vec::with_capacity(text.len() + 1);
        let mut bytes = Vec::with_capacity(text.len() + 1);
        let mut at = 0;
        for (i, c) in text.char_indices() {
            cols.push(at);
            bytes.push(i);
            at += shown_width(c);
        }
        cols.push(at);
        bytes.push(text.len());
        Shown { text, cols, bytes }
    }

    /// The column char `i` starts at; the line's width past its end.
    fn col(&self, i: usize) -> usize {
        self.cols[i.min(self.cols.len() - 1)]
    }

    /// The chars of white space the line starts with.
    fn indent(&self) -> usize {
        self.text.chars().take_while(|c| c.is_whitespace()).count()
    }

    /// The chars `start..end` (`end` `None`: to the line's end) shown in the page beside a
    /// gutter of `digits`, keeping column `keep` and `CONTEXT` columns before it.
    fn window(&self, digits: usize, keep: usize) -> (usize, Option<usize>) {
        let page = WIDTH - (digits + 3);
        let total = self.cols[self.cols.len() - 1];
        if total <= page {
            return (0, None);
        }
        // `keep` is at most the line's width, so some char starts at or after its context.
        let start = self
            .cols
            .partition_point(|&c| c < keep.saturating_sub(CONTEXT));
        let left = self.cols[start];
        let room = page - if start > 0 { CUT.len() } else { 0 };
        if total - left <= room {
            return (start, None);
        }
        let right = left + room - CUT.len();
        (start, Some(self.cols.partition_point(|&c| c <= right) - 1))
    }

    /// Writes line `n` beside the gutter, its chars `start..end`, with `CUT` where cut.
    fn write(&self, out: &mut String, n: u32, digits: usize, start: usize, end: Option<usize>) {
        out.push_str(&format!("{n:>digits$} |"));
        let chars = self.cols.len() - 1;
        let end_at = end.unwrap_or(chars);
        if chars > 0 {
            out.push(' ');
        }
        if start > 0 {
            out.push_str(CUT);
        }
        let shown = &self.text[self.bytes[start]..self.bytes[end_at]];
        for c in shown.chars() {
            match c {
                '\t' => out.push_str(&" ".repeat(TAB)),
                c if hidden(c) => out.push('\u{FFFD}'),
                c => out.push(c),
            }
        }
        if end_at < chars {
            out.push_str(CUT);
        }
        out.push('\n');
    }
}

/// The columns `text` takes, as a shown line counts them.
fn text_width(text: &str) -> usize {
    text.chars().map(shown_width).sum()
}

/// The columns `c` takes in a shown line: `TAB` for a tab, one for a hidden char (shown as
/// U+FFFD), else its display width.
fn shown_width(c: char) -> usize {
    match c {
        '\t' => TAB,
        c if hidden(c) => 1,
        c => char_width(c),
    }
}

/// std::width's tables, decoded once from the embedded module: the display widths a Weir
/// program's `char_width` answers.
struct Widths {
    root: Vec<u8>,
    middle: Vec<u8>,
    leaves: Vec<u8>,
}

static WIDTHS: LazyLock<Widths> = LazyLock::new(|| {
    let (_, src) = (crate::stdlib::FILES.iter())
        .find(|(name, _)| *name == "width.weir")
        .expect("std embeds width.weir");
    let table = |name: &str| {
        let head = format!("fn {name}() -> &[u8] {{\n    b\"");
        let body = &src[src.find(&head).expect("std::width's table") + head.len()..];
        let body = &body[..body.find("\"\n}").expect("the table's literal ends")];
        decode_bytes(body).expect("std::width's table is a byte string")
    };
    Widths {
        root: table("width_root"),
        middle: table("width_middle"),
        leaves: table("width_leaves"),
    }
});

/// The columns `c` takes by std::width's table (`lookup`, outside an East Asian context): 2 for a
/// Wide or Fullwidth character, 0 for a combining mark, else 1, a control char included (a line
/// feed, which no shown line holds, aside).
fn char_width(c: char) -> usize {
    let w = &*WIDTHS;
    let u = c as usize;
    let byte = |t: &[u8], i: usize| usize::from(t.get(i).copied().unwrap_or(0));
    let m = byte(&w.root, u >> 13) * 64 + ((u >> 7) & 63);
    let l = byte(&w.middle, m) * 32 + ((u >> 2) & 31);
    match (byte(&w.leaves, l) >> (2 * (u & 3))) & 3 {
        3 => match c {
            '\u{17D8}' => 3,
            '\u{FE01}' | '\u{FE0E}' | '\u{FE0F}' => 0,
            '\u{5DC}'
            | '\u{622}'..='\u{882}'
            | '\u{1780}'..='\u{17AF}'
            | '\u{1A10}'
            | '\u{2D31}'..='\u{2D6F}'
            | '\u{A4FC}'..='\u{A4FD}'
            | '\u{10C03}'
            | '\u{16D67}'
            | '\u{16D68}'
            | '\u{1F1E6}'..='\u{1F1FF}' => 1,
            _ => 2,
        },
        w => w,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Over every string of up to six of the characters that can end a sentence or hide its
    /// end, the head and the rest rejoin to the input around a sentence end, the head holds no
    /// earlier end, and a message with no end is its own head.
    #[test]
    fn split_headline_rejoins_its_input() {
        const ALPHABET: [char; 9] = ['a', ' ', '.', ';', ':', '`', '(', ')', '['];
        let mut s = String::new();
        let mut stack: Vec<usize> = Vec::new();
        let mut checked = 0;
        loop {
            let (head, rest) = split_headline(&s);
            match rest {
                Some(rest) => {
                    let sep = &s[head.len()..s.len() - rest.len()];
                    assert!(matches!(sep, ". " | "; " | ": "), "{s:?}");
                    assert_eq!([head, sep, rest].concat(), s);
                    assert!(!rest.is_empty() && !head.is_empty(), "{s:?}");
                    assert_eq!(split_headline(head).1, None, "{s:?}: an earlier end");
                }
                None => assert_eq!(head, s),
            }
            checked += 1;
            // The next string in length-then-lexicographic order.
            match stack.iter().rposition(|&k| k + 1 < ALPHABET.len()) {
                Some(i) => {
                    stack[i] += 1;
                    stack[i + 1..].fill(0);
                }
                None if stack.len() == 6 => break,
                None => {
                    stack.fill(0);
                    stack.push(0);
                }
            }
            s = stack.iter().map(|&k| ALPHABET[k]).collect();
        }
        assert_eq!(checked, (0..=6).map(|n| 9usize.pow(n)).sum::<usize>());
    }

    #[test]
    fn split_headline_ends_no_sentence_in_code_or_parentheses() {
        assert_eq!(
            split_headline("`a: b` (c; d) e: f"),
            ("`a: b` (c; d) e", Some("f"))
        );
        assert_eq!(split_headline("a `b; c` d"), ("a `b; c` d", None));
        assert_eq!(split_headline("std::buf: x"), ("std::buf", Some("x")));
        assert_eq!(split_headline("ends here: "), ("ends here: ", None));
        assert_eq!(
            split_headline("`f(12)` needs `12 < 10`: x"),
            ("`f(12)` needs `12 < 10`", Some("x"))
        );
    }

    /// The review's fifteen messages whose first `: ` follows a head that only names a thing
    /// (round r11349): none is cut there. Those with a later end are cut at it, the head then
    /// holding the claim; the others head with the whole message.
    #[test]
    fn a_head_that_only_names_a_thing_is_no_sentence() {
        let change = |x: &str, f: &str| {
            format!(
                "`{f}`: `{x}` may change behind this path (an `&mut` borrow of it was taken, or a closure or `par` body that writes it was made), so no fact names it; put `Panic` in the row to trap instead, or use a wrapping or `checked_` form"
            )
        };
        let cut: Vec<String> = [
            ("v.len", "add_proved"),
            ("c.n", "add_proved"),
            ("a", "add_proved"),
            ("d.k", "div_proved"),
            ("x", "add_proved"),
        ]
        .iter()
        .map(|(x, f)| change(x, f))
        .collect();
        for m in &cut {
            let (head, rest) = split_headline(m);
            assert!(head.ends_with("so no fact names it"), "{head}");
            assert_eq!(
                rest,
                Some(
                    "put `Panic` in the row to trap instead, or use a wrapping or `checked_` form"
                )
            );
        }
        let whole = [
            "`model` handler `GetSim`: a model declares the attributes of the linked handler `GetLib`, so both installations are one capability",
            "`link` handler `BadLib`: a foreign effect's ops are calls of C, `tail` or `terminal`, and `go` is declared `fallible`",
            "`model` handler `BadSim`: a model declares the attributes of the linked handler `BadLib`, so both installations are one capability",
            "`model` handler `BadSim`: a foreign effect's ops are calls of C, `tail` or `terminal`, and `go` is declared `fallible`",
            "`model` handler `DescSim2`: effect `Desc` has one `model` handler, the one the root supplies",
            "`model` handler `LoneSim`: a model stands in for a linked handler, and effect `Lone` has no `link` handler",
            "`inside(z)`: `z` is no other capability parameter or borrow parameter of this signature",
            "`inside(n)`: `n` is no other capability parameter or borrow parameter of this signature",
            "`link \"weir_rt_heap_alloc\"`: `main` and `weir_…` are the program's and its runtime's own symbols",
            "`fields<Buf<Int>[_]>()`: field `data` of `Buf` is a raw pointer (`Ptr[_] Int`), whose obligations code over abstract fields cannot meet",
        ];
        for m in whole {
            assert_eq!(split_headline(m), (m, None));
        }
    }

    /// A bidirectional control shows as U+FFFD, one column wide, so the terminal draws the line
    /// in the order its carets count; in a message too.
    #[test]
    fn a_bidirectional_control_shows_as_a_replacement_char() {
        for c in [
            '\u{200E}', '\u{200F}', '\u{202A}', '\u{202E}', '\u{2066}', '\u{2069}',
        ] {
            let sm = one_file(&format!("let s = \"a{c}b\"; x\n"));
            let shown = human_of(&error(at(1, 16, 1, 17), &format!("m{c}"), Vec::new()), &sm);
            let caret = format!("  | {}^", " ".repeat(15));
            assert_eq!(
                shown,
                format!(
                    "error[R-Loan]: m\u{FFFD}\n --> t.weir:1:16\n  |\n1 | let s = \"a\u{FFFD}b\"; x\n{caret}\n\n"
                )
            );
        }
    }

    /// Diagnostics rendered by separate calls are separated as those of one call are: each
    /// ends with a blank line.
    #[test]
    fn every_diagnostic_ends_with_a_blank_line() {
        let sm = one_file("x\ny\n");
        let (a, b) = (
            error(at(1, 1, 1, 2), "a", Vec::new()),
            error(at(2, 1, 2, 2), "b", Vec::new()),
        );
        let one = render(&[a.clone(), b.clone()], Layout::Human, &sm);
        let two = render(&[a], Layout::Human, &sm) + &render(&[b], Layout::Human, &sm);
        assert_eq!(one, two);
        assert!(one.contains("  | ^\n\nerror[R-Loan]: b\n"), "{one}");
    }

    /// std::width's tables decode: a CJK ideograph, a Hangul syllable, a fullwidth letter and an
    /// emoji take 2 columns, a combining mark and a zero-width space 0, a Latin letter, an
    /// Ambiguous one and every printable ASCII char 1, and the characters std::width's table
    /// marks special take what its `lookup` answers for them.
    #[test]
    fn widths_are_std_widths() {
        let w: Vec<usize> = "漢한Ａ😀\u{301}\u{200B}éα€"
            .chars()
            .map(char_width)
            .collect();
        assert_eq!(w, [2, 2, 2, 2, 0, 0, 1, 1, 1]);
        assert!((' '..='~').all(|c| char_width(c) == 1));
        let special: Vec<usize> = "\u{17D8}\u{FE0F}\u{5DC}\u{1F1E6}\u{1F3FB}"
            .chars()
            .map(char_width)
            .collect();
        assert_eq!(special, [3, 0, 1, 1, 2]);
        assert_eq!(text_width("a\tb\u{1}\u{85}"), 2 + TAB + 2);
    }

    /// The source map of one file, `t.weir`, holding `src`.
    fn one_file(src: &str) -> SourceMap {
        let mut sm = SourceMap::default();
        sm.add_surface(crate::syntax::FileId::ENTRY, "t.weir", src);
        sm
    }

    /// A range of `t.weir`.
    fn at(line: u32, col: u32, end_line: u32, end_col: u32) -> Location {
        Location {
            file_id: crate::syntax::FileId::ENTRY,
            file: "t.weir".into(),
            line,
            col,
            end_line,
            end_col,
        }
    }

    /// An error of `t.weir` at `primary`.
    fn error(primary: Location, message: &str, fixes: Vec<Fix>) -> Diagnostic {
        Diagnostic {
            code: Code::Check(Rule::Loan),
            severity: super::super::Severity::Error,
            primary,
            message: message.into(),
            notes: Vec::new(),
            chain: Vec::new(),
            fixes,
            tag: None,
        }
    }

    fn human_of(d: &Diagnostic, sm: &SourceMap) -> String {
        render(std::slice::from_ref(d), Layout::Human, sm)
    }

    /// A fix that edits more than one line, or writes a line break, prints its title alone.
    #[test]
    fn a_fix_that_is_no_one_line_edit_prints_its_title_alone() {
        let sm = one_file("fn f() {\n    g()\n}\n");
        for (location, new_text) in [(at(1, 1, 2, 1), "x"), (at(2, 5, 2, 5), "a;\n    ")] {
            let fix = Fix {
                class: super::super::FixClass::Suggestion,
                title: "do it".into(),
                edits: vec![super::super::TextEdit {
                    location,
                    new_text: new_text.into(),
                }],
            };
            let shown = human_of(&error(at(2, 5, 2, 8), "m", vec![fix]), &sm);
            assert!(shown.ends_with("  |     ^^^\nhelp: do it\n\n"), "{shown}");
        }
    }

    /// A header of exactly `WIDTH` columns keeps its message whole; one column more splits it.
    #[test]
    fn a_header_splits_only_past_the_page() {
        let sm = one_file("x\n");
        let label = "error[R-Loan]: ";
        let fits = format!("{}: tail", "a".repeat(WIDTH - label.len() - 6));
        assert_eq!(label.len() + fits.len(), WIDTH);
        let shown = human_of(&error(at(1, 1, 1, 2), &fits, Vec::new()), &sm);
        assert!(shown.starts_with(&format!("{label}{fits}\n")), "{shown}");
        let over = format!("a{fits}");
        let shown = human_of(&error(at(1, 1, 1, 2), &over, Vec::new()), &sm);
        assert!(shown.starts_with(&format!("{label}a{}\n", &fits[..fits.len() - 6])));
        assert!(shown.ends_with("  = tail\n\n"), "{shown}");
    }

    /// A span that ends at column 1 of a line ends with the line before: its carets run to that
    /// line's end, and the line it names is not shown.
    #[test]
    fn a_span_ending_at_a_line_start_ends_on_the_line_before() {
        let sm = one_file("fn f() {\n    g();\n    h();\n}\n");
        let shown = human_of(&error(at(2, 5, 4, 1), "m", Vec::new()), &sm);
        assert_eq!(
            shown,
            "error[R-Loan]: m\n --> t.weir:2:5\n  |\n2 |     g();\n  |     ^^^^\n3 |     h();\n  |     ^^^^\n\n"
        );
    }

    /// A control char other than a tab shows as U+FFFD, one column wide.
    #[test]
    fn a_control_char_shows_as_a_replacement_char() {
        let sm = one_file("a\u{1}b = c\n");
        let shown = human_of(&error(at(1, 3, 1, 4), "m", Vec::new()), &sm);
        assert!(
            shown.ends_with("1 | a\u{FFFD}b = c\n  |   ^\n\n"),
            "{shown}"
        );
    }

    /// A long line keeps its start when its span is near it, filling the page to its last
    /// column, and its end, uncut, when the rest from its span's context fills the page exactly.
    #[test]
    fn a_long_line_is_cut_only_where_it_must_be() {
        let text = format!("{}end", "x".repeat(150));
        let g = Gutter { digits: 1 };
        let mut out = String::new();
        g.row(&mut out, 7, &Shown::of(&text), 4, Some(5), '^');
        let first = out.lines().next().expect("the line");
        assert!(
            first.starts_with("7 | xxxx") && first.ends_with("x..."),
            "{out}"
        );
        assert_eq!(text_width(first), WIDTH);
        let mut out = String::new();
        g.row(&mut out, 7, &Shown::of(&text), 76, Some(77), '^');
        let first = out.lines().next().expect("the line");
        assert!(
            first.starts_with("7 | ...x") && first.ends_with("xend"),
            "{out}"
        );
        assert_eq!(text_width(first), WIDTH);
    }

    /// A line wider than the page is cut around the span, which its carets still mark.
    #[test]
    fn a_long_line_is_windowed_around_its_span() {
        let text = format!("{}target{}", "x".repeat(150), "y".repeat(150));
        let g = Gutter { digits: 1 };
        let mut out = String::new();
        g.row(&mut out, 7, &Shown::of(&text), 150, Some(156), '^');
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.len(), 2);
        assert!(lines.iter().all(|l| text_width(l) <= WIDTH), "{out}");
        assert!(
            lines[0].starts_with("7 | ...x") && lines[0].ends_with("y..."),
            "{out}"
        );
        let caret = lines[1].find('^').expect("carets");
        assert_eq!(&lines[0][caret..caret + 6], "target");
        assert_eq!(lines[1].matches('^').count(), 6);
    }
}
