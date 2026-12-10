//! Doc tests (surface.md §15): each fenced block of a doc comment whose info string is `weir`,
//! or empty, is a whole program, run and compared as `weir run` prints it. `weir test` runs a
//! package's (`cli::test`), and tests/std.rs std's, both through `judge`.
//!
//! A block is the program it shows, nothing added: its own `use` lines and its own `fn main`,
//! whose row is written, as every row is (decision 351). `weir no_run` is checked and not run;
//! `weir error R-X …` must be refused, by exactly those rules. The `//> ` lines that close a
//! block are what `weir run` prints for it saved as `main.weir`; with none, its run must end in
//! an outcome value, as a `#[test]`'s must.

use std::collections::BTreeSet;
use std::path::Path;

use crate::Analysis;
use crate::cli::{self, Command, Gate};
use crate::coins::CoinPath;
use crate::diagnostics::{self, Code, Diagnostic, Layout, Scope};
use crate::exit::Exit;
use crate::interp::Limits;
use crate::package::Packages;
use crate::surface::cst::{Node, SyntaxKind as K};
use crate::surface::lex::{Token, TokenKind};
use crate::surface::{Loader, PackageRoot};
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
    let (root, _) = crate::surface::parse::parse(FileId::ENTRY, src);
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

/// How a doc test ended: `Exit::Ok` when it passed; else the exit `weir test` counts it as
/// (`Diagnostics` for a program that does not check as its block says, `Failed` for one whose
/// output differs, the run's for one that ended otherwise), and what to show.
pub struct Judged {
    pub exit: Exit,
    pub report: String,
}

/// Where a doc test's program is loaded from, its file shown as, and its failures rendered in.
pub struct Placement<'a> {
    /// The path its program is loaded at, which its `use` lines resolve from: the package's
    /// root, or the documented file's directory outside a package.
    pub entry: &'a str,
    /// The documented file, as messages show it.
    pub file: &'a str,
    /// The layout of the diagnostics a failure shows (`weir test --format`).
    pub layout: Layout,
}

/// Judges doc test `t` loaded at `at` through `loader`, its run limited by `limits`.
///
/// Its program is a root of its package, never a module: it owes no interface
/// (`Packages::of_doc_test`) and no manifest line grants it `unsafe` (`DocLoader`). An `error`
/// block names the rules of the errors that are the block's own: their primary position or a
/// note in the block (a duplicate `impl` is reported at the later of the two); an error of a
/// file it imports alone fails it, as a plain block's does, shown after the block's own under
/// a line that says so. A footer is compared with `weir run`'s output, which is human whatever
/// `at.layout`, the layout of what a failure shows, and which shows every file by its path
/// from the entry's directory. A failure that is not a footer's difference shows the program
/// as placed at the documented file's lines and columns (`DocTest::placed`), so every position
/// in it is the file's, when that copy says what the block's own says, positions aside (a
/// string literal over several lines takes their indentation): else the block's own,
/// `main.weir`'s, saying so.
pub fn judge(t: &DocTest, at: &Placement<'_>, loader: &dyn Loader, limits: Limits) -> Judged {
    let judged = judged(t, at, loader, limits);
    match (judged.exit, judged.report.trim().is_empty()) {
        (Exit::Ok, _) | (_, false) => judged,
        (exit, true) => Judged {
            exit,
            report: format!(
                "`weir run` of the block saved as `main.weir` ends with exit {} and prints nothing",
                exit.code()
            ),
        },
    }
}

/// The line before a failure shown in the block's own positions, `main.weir`'s.
const OWN_POSITIONS: &str =
    "(in the block's own lines, as `main.weir`: placed at the file's lines it runs otherwise)";

fn judged(t: &DocTest, at: &Placement<'_>, loader: &dyn Loader, limits: Limits) -> Judged {
    let fail = |exit, report: String| Judged { exit, report };
    let expected = footer(&t.program);
    let run = Command::Run {
        gate: Gate::Checked,
        coins: CoinPath::default(),
        explain: false,
        trace: None,
        limits,
    };
    let doc_loader = DocLoader {
        inner: loader,
        entry: Path::new(at.entry),
    };
    // The block's own program shows its files as `weir run main.weir` in the entry's directory;
    // the placed one, under the documented file's name, shows them as the command named them.
    let load = |src: &str, shown: &str| {
        let mut an = Analysis::load(at.entry, src, &doc_loader, run.load_options(false));
        if shown == SHOWN {
            an.show_files_from_entry_dir();
        }
        an.show_entry_as(shown);
        let packages = Packages::of_doc_test(&an);
        (an, packages)
    };
    let (an, packages) = load(&t.program, SHOWN);
    let packages = match packages {
        Ok(p) => p,
        Err(e) => return fail(Exit::Refused, e),
    };
    let check = |an: &Analysis, packages: &Packages| {
        diagnostics::reported(an, Scope::Check, &packages.diagnostics(an))
    };
    // The program at the documented file's lines, shown under its name.
    let placed = || {
        let (an, packages) = load(&t.placed, at.file);
        (an, packages.unwrap_or_default())
    };
    // What a failure that is the check's shows: the placed program's diagnostics when they say
    // what the block's own say, positions aside, else the block's own.
    let shown_check = || {
        let own = check(&an, &packages);
        let (pa, pp) = placed();
        let ds = check(&pa, &pp);
        let said = |ds: &[Diagnostic]| -> Vec<(Code, String)> {
            ds.iter().map(|d| (d.code, d.message.clone())).collect()
        };
        match said(&ds) == said(&own) {
            true => shown(&ds, &pa, at.layout),
            false => format!("{OWN_POSITIONS}\n{}", shown(&own, &an, at.layout)),
        }
    };
    // The rules of the block's own errors, and whether a file it imports has one of its own.
    let errors = || -> (BTreeSet<&'static str>, bool) {
        let entry = an.entry_file();
        let ds = check(&an, &packages);
        let (own, other): (Vec<&Diagnostic>, Vec<&Diagnostic>) = (ds.iter())
            .filter(|d| d.is_error())
            .partition(|d| owned(entry, d));
        (
            own.iter().map(|d| d.code.name()).collect(),
            !other.is_empty(),
        )
    };
    // A footer is `weir run`'s output: human, whatever the command's layout.
    let human =
        |an: &Analysis, packages: &Packages| cli::printed(an, packages, &run, Layout::Human);
    let named = |codes: &[Code]| codes.iter().map(|c| c.name()).collect::<BTreeSet<_>>();
    match (&t.mode, expected) {
        (Mode::Invalid(m), _) => fail(Exit::Failed, m.clone()),
        (Mode::NoRun, Some(_)) => fail(
            Exit::Failed,
            "a `no_run` block has no output to compare: delete its `//> ` lines".to_string(),
        ),
        (Mode::NoRun, None) => match errors() {
            (own, false) if own.is_empty() => fail(Exit::Ok, String::new()),
            _ => fail(Exit::Diagnostics, shown_check()),
        },
        (Mode::Error(codes), expected) => {
            let (want, (got, other)) = (named(codes), errors());
            if other {
                return fail(Exit::Diagnostics, shown_check());
            }
            if got.is_empty() {
                return fail(
                    Exit::Failed,
                    format!("expected an error of {}; the block checks", list(&want)),
                );
            }
            if got != want {
                return fail(
                    Exit::Failed,
                    format!(
                        "expected errors of {}, got {}:\n{}",
                        list(&want),
                        list(&got),
                        shown_check()
                    ),
                );
            }
            match expected {
                Some(e) => compared(&human(&an, &packages).text, &e),
                None => fail(Exit::Ok, String::new()),
            }
        }
        (Mode::Run, expected) => {
            let p = human(&an, &packages);
            match (p.exit, expected) {
                (Exit::Diagnostics, _) => fail(Exit::Diagnostics, shown_check()),
                (_, Some(e)) => compared(&p.text, &e),
                (Exit::Ok, None) => fail(Exit::Ok, String::new()),
                (exit, None) => {
                    // The run again at the file's lines, whose positions the report shows,
                    // unless that copy ends otherwise.
                    let (pa, pp) = placed();
                    let again = cli::printed(&pa, &pp, &run, Layout::Human);
                    let same = again.exit == exit && outcome(&again.text) == outcome(&p.text);
                    let in_layout =
                        |an: &Analysis, packages: &Packages, human: String| match at.layout {
                            Layout::Human => human,
                            layout => cli::printed(an, packages, &run, layout).text,
                        };
                    let text = match same {
                        true => in_layout(&pa, &pp, again.text),
                        false => {
                            let own = in_layout(&an, &packages, p.text);
                            format!("{OWN_POSITIONS}\n{own}")
                        }
                    };
                    let exit = match exit {
                        Exit::Program(_) => Exit::Failed,
                        exit => exit,
                    };
                    fail(exit, text)
                }
            }
        }
    }
}

/// Whether diagnostic `d` is the block's, the program's `entry`: its primary position or a note
/// is there.
fn owned(entry: FileId, d: &Diagnostic) -> bool {
    d.primary.file_id == entry || d.notes.iter().any(|n| n.location.file_id == entry)
}

/// `ds`, diagnostics of `an`, as `layout` prints them: the block's own first, then those of the
/// files it imports, under a line that says so when one is an error.
fn shown(ds: &[Diagnostic], an: &Analysis, layout: Layout) -> String {
    let (own, other): (Vec<Diagnostic>, Vec<Diagnostic>) =
        (ds.iter().cloned()).partition(|d| owned(an.entry_file(), d));
    let mut out = diagnostics::render(&own, layout, an.sources());
    if other.iter().any(Diagnostic::is_error) {
        out.push_str("a file it imports has errors:\n");
    }
    out.push_str(&diagnostics::render(&other, layout, an.sources()));
    out
}

/// A run's `outcome:` line, each ` at <line>:<col>` in it removed: what the run ended with,
/// wherever its program's lines are.
fn outcome(text: &str) -> Option<String> {
    let line = text.lines().find(|l| l.starts_with("outcome:"))?;
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(i) = rest.find(" at ") {
        out.push_str(&rest[..i]);
        let after = &rest[i + 4..];
        let at = after.trim_start_matches(|c: char| c.is_ascii_digit() || c == ':');
        if at.len() == after.len() {
            out.push_str(" at ");
        }
        rest = at;
    }
    out.push_str(rest);
    Some(out)
}

/// A doc test's loader: `inner`, whose file at `entry` is the block's program, its package's
/// root, which no manifest line grants `unsafe` (`Loader::doc_test`).
struct DocLoader<'a> {
    inner: &'a dyn Loader,
    entry: &'a Path,
}

impl Loader for DocLoader<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        self.inner.load(path)
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        self.inner.package(dir)
    }

    fn doc_test(&self, path: &Path) -> bool {
        path == self.entry
    }
}

/// A run's output `got` against the footer `expected`.
fn compared(got: &str, expected: &str) -> Judged {
    match same_output(got, expected) {
        true => Judged {
            exit: Exit::Ok,
            report: String::new(),
        },
        false => Judged {
            exit: Exit::Failed,
            report: format!(
                "its `//> ` lines differ from what `weir run` prints:\nexpected:\n{}\ngot:\n{}",
                expected.trim_end(),
                got.trim_end()
            ),
        },
    }
}

/// `R-Loan, R-Escape`.
fn list(rules: &BTreeSet<&str>) -> String {
    rules.iter().copied().collect::<Vec<_>>().join(", ")
}
