//! Doc tests (surface.md §15): each fenced block of a doc comment whose info string is `weir`,
//! or empty, is a whole program, run and compared as `weir run` prints it. `weir test` runs a
//! package's (`cli::testing::test`), and tests/std.rs std's, both judged by
//! `cli::testing::judge`.
//!
//! A block is the program it shows, nothing added: its own `use` lines and its own `fn main`,
//! whose row is written, as every row is (decision 351). `weir no_run` is checked and not run;
//! `weir error R-X …` must be refused, by exactly those rules. The `//> ` lines that close a
//! block are what `weir run` prints for it saved as `main.weir`; with none, its run must end in
//! an outcome value, as a `#[test]`'s must.

use crate::diagnostics::Code;
use crate::surface::read::cst::{Node, SyntaxKind as K};
use crate::surface::read::lex::{Token, TokenKind};
use crate::syntax::FileId;

/// The name a doc test's program is shown under in its output, `//> ` lines included: the
/// file a reader saves it to.
pub const SHOWN: &str = "main.weir";

/// What a doc test asks of its program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode {
    /// ` ```weir ` or ` ``` `: it checks and runs.
    Run,
    /// ` ```weir no_run `: it checks.
    NoRun,
    /// ` ```weir error R-X … `: it is refused, its errors' rules exactly these.
    Error(Vec<Code>),
    /// An info string starting `weir` that is none of these, or an unclosed fence: the block
    /// fails with this message.
    Invalid(String),
}

/// One fenced block of a doc comment that is a doc test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocTest {
    /// The documented member's path (`std::option::Option::map`), the module's for a `//!`
    /// block.
    pub item: String,
    /// The fence's line in its file, from 1.
    pub line: usize,
    pub mode: Mode,
    /// The program: the block's lines without their doc marker and the one space after it.
    pub program: String,
    /// The program placed at its file's lines and columns: blank lines before it and each
    /// line's doc marker turned to spaces, so every position in it is the file's.
    pub placed: String,
}

/// The doc tests of surface file `src`, whose module is `module` (`std::option`), in source
/// order.
pub fn tests(src: &str, module: &str) -> Vec<DocTest> {
    let (root, _) = crate::surface::read::parse::parse(FileId::ENTRY, src);
    let starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let mut out = Vec::new();
    let lines: Vec<&Token> = root.module_doc_tokens().collect();
    blocks(src, &starts, &lines, module, &mut out);
    members(&root, src, &starts, module, &mut out);
    out.sort_by_key(|t| t.line);
    out
}

/// The doc tests of each member under `n`, its path `path`.
fn members(n: &Node, src: &str, starts: &[usize], path: &str, out: &mut Vec<DocTest>) {
    for m in n.child_nodes() {
        let at = match m.kind.documented() {
            true => join(path, &name(m, src)),
            false => path.to_string(),
        };
        let lines: Vec<&Token> = m.doc_tokens().collect();
        blocks(src, starts, &lines, &at, out);
        members(m, src, starts, &at, out);
    }
}

fn join(path: &str, name: &str) -> String {
    match (path.is_empty(), name.is_empty()) {
        (_, true) => path.to_string(),
        (true, false) => name.to_string(),
        (false, false) => format!("{path}::{name}"),
    }
}

/// A member's name: an `impl`'s is its type's first identifier, any other's its own first
/// identifier token (never one of its attributes', `#[on_abort = abandon]`), as `weir doc`
/// names it.
fn name(n: &Node, src: &str) -> String {
    let first = match n.kind {
        K::Impl => n.child_nodes_of(K::Ty).last().and_then(|ty| {
            let mut first = None;
            ty.each_token(&mut |t| {
                if first.is_none() && t.kind == TokenKind::Ident {
                    first = Some(t);
                }
            });
            first
        }),
        _ => n.tokens().find(|t| t.kind == TokenKind::Ident),
    };
    first.map_or_else(String::new, |t| t.text(src).to_string())
}

/// One doc comment line: its line in the file (from 1), the column its text starts at (bytes
/// from the line's start), and its text.
struct DocLine<'s> {
    line: usize,
    col: usize,
    text: &'s str,
}

/// The doc tests among the fenced blocks of the doc comment whose lines are `tokens`.
fn blocks<'s>(
    src: &'s str,
    starts: &[usize],
    tokens: &[&Token],
    item: &str,
    out: &mut Vec<DocTest>,
) {
    let lines: Vec<DocLine> = (tokens.iter())
        .map(|t| {
            let (lo, hi) = (t.lo as usize, t.hi as usize);
            let line = starts.partition_point(|&s| s <= lo);
            let body = src[lo..hi].get(3..).unwrap_or("");
            let text = body.strip_prefix(' ').unwrap_or(body).trim_end();
            let col = lo - starts[line - 1] + 3 + usize::from(body.starts_with(' '));
            DocLine { line, col, text }
        })
        .collect();
    let mut i = 0;
    while i < lines.len() {
        let open = &lines[i];
        let indent = open.text.len() - open.text.trim_start().len();
        let Some((ticks, info)) = super::fence_open(open.text) else {
            i += 1;
            continue;
        };
        let close = (i + 1..lines.len()).find(|&j| super::fence_closes(lines[j].text, ticks));
        let body = &lines[i + 1..close.unwrap_or(lines.len())];
        i = close.map_or(lines.len(), |j| j + 1);
        let mut words = info.split_whitespace();
        let mode = match words.next() {
            None | Some("weir") => mode(words.collect()),
            // A form another tool reads as Weir (rustdoc's `weir,no_run`, `Weir`, pandoc's
            // `{.weir}`): what `weir doc` shows as code is a doc test or fails saying why.
            Some(w) if w.to_lowercase().starts_with("weir") || w.contains([',', '{']) => {
                Mode::Invalid(format!(
                    "`{info}` is no doc test: write `weir`, `weir no_run` or `weir error <rule>…`"
                ))
            }
            Some(_) => continue,
        };
        let mode = match close {
            Some(_) => mode,
            None => Mode::Invalid("the block has no closing fence".to_string()),
        };
        let strip = |l: &DocLine<'s>| -> (usize, &'s str) {
            let lead = l.text.len() - l.text.trim_start().len();
            (lead.min(indent), &l.text[lead.min(indent)..])
        };
        let program = (body.iter()).map(|l| format!("{}\n", strip(l).1)).collect();
        let mut placed = String::new();
        let mut at = 1;
        for l in body {
            while at < l.line {
                placed.push('\n');
                at += 1;
            }
            let (cut, text) = strip(l);
            placed.push_str(&" ".repeat(l.col + cut));
            placed.push_str(text);
            placed.push('\n');
            at += 1;
        }
        out.push(DocTest {
            item: item.to_string(),
            line: open.line,
            mode,
            program,
            placed,
        });
    }
}

/// The mode the words after `weir` in an info string ask for.
fn mode(words: Vec<&str>) -> Mode {
    match words[..] {
        [] => Mode::Run,
        ["no_run"] => Mode::NoRun,
        ["error", ref rules @ ..] if !rules.is_empty() => {
            let codes: Result<Vec<Code>, &str> = (rules.iter())
                .map(|r| Code::from_name(r).ok_or(*r))
                .collect();
            match codes {
                Ok(codes) => Mode::Error(codes),
                Err(r) => Mode::Invalid(format!(
                    "`{r}` names no rule (`weir explain --list` lists them)"
                )),
            }
        }
        _ => Mode::Invalid(format!(
            "`weir {}` is no doc test: write `weir`, `weir no_run` or `weir error <rule>…`",
            words.join(" ")
        )),
    }
}

/// The `//> ` lines that close a program: what it prints. `None` when it has none.
pub fn footer(src: &str) -> Option<String> {
    let lines: Vec<&str> = (src.lines())
        .filter_map(|l| l.strip_prefix("//>"))
        .map(|l| l.strip_prefix(' ').unwrap_or(l))
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// Whether a command's output `got` is what a footer `expected` says, each line's trailing
/// whitespace aside (a doc cannot show the `trace: ` of an empty trace) and trailing blank lines
/// too.
pub fn same_output(got: &str, expected: &str) -> bool {
    normalize(got) == normalize(expected)
}

fn normalize(s: &str) -> String {
    (s.trim_end().lines())
        .map(str::trim_end)
        .collect::<Vec<_>>()
        .join("\n")
}
