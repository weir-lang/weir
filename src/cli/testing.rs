//! `weir test` (docs/commands.md): the program's diagnostics, then its `#[test]`s and its doc
//! tests run by the interpreter (kept outcomes read back, `kept::outcomes`), explored, or built
//! natively, each test's end printed and the worst one's exit returned. The dispatcher
//! (`super::command`) is its one caller. A doc test is judged as `weir run` prints its block
//! (`judge`), here and in tests/std.rs, which judges std's.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::Path;
use std::process::Output;

use super::{Checked, Chosen, Command, Gate, TestCmd, TestRunner, print, toolchain};
use crate::Analysis;
use crate::check::Index;
use crate::cli;
use crate::coins::CoinPath;
use crate::diagnostics::{self, Code, Diagnostic, Layout, Scope};
use crate::doc::doctest::{DocTest, Mode, SHOWN, footer, same_output};
use crate::exit::Exit;
use crate::interp::{self, Exploration, ExploreBudget, Forced, Limits};
use crate::kept::outcomes;
use crate::native::{BuildError, BuildOpts};
use crate::package::Packages;
use crate::por::Reduction;
use crate::runnable::{self, Around, Blocked, Cause, Through, Verdict};
use crate::surface::{Loader, PackageRoot};
use crate::syntax::{FileId, ItemId, SourceMap, Span};

/// `weir test`: every diagnostic `weir check` reports, in `layout`, then the tests
/// (`run_tests`). A rejected program runs the tests its errors leave clean, when its Core W
/// holds every test (`runnable::around`), and exits 1 however they end.
pub(super) fn test(
    an: &Analysis,
    packages: &Packages,
    Checked { pkg, kept }: Checked<'_>,
    TestCmd {
        runner,
        budget,
        limits,
        chosen,
    }: TestCmd<'_>,
    layout: Layout,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Exit {
    // A kept check reported nothing; else the check, kept for a later run when it reports
    // nothing.
    let ds = match kept {
        Some(_) => diagnostics::reported_clean(an, pkg),
        None => diagnostics::reported(an, Scope::Check, pkg),
    };
    if kept.is_none() && ds.is_empty() {
        an.keep();
    }
    let rejected = ds.iter().any(Diagnostic::is_error);
    print(&ds, layout, an.sources(), err);
    // Before the test lines, which name the errors: stderr is buffered to the end (main.rs).
    let _ = err.flush();
    let around = match rejected {
        true => match runnable::around(an, &ds) {
            Some(around) => Some(around),
            None => return Exit::Diagnostics,
        },
        false => None,
    };
    let accepted;
    let idx = match &around {
        Some(around) => around.index(),
        None => {
            accepted = kept.unwrap_or_else(|| an.accepted().expect("accepted"));
            &accepted
        }
    };
    let sources = an.sources();
    let own = |span: Span| packages.own(an, sources.range(span).0);
    let cases = doc_cases(an, packages);
    let runs = match runner {
        TestRunner::Native => DocRuns::Skipped("--native"),
        TestRunner::Explore => DocRuns::Skipped("--explore"),
        TestRunner::Run if !chosen.coins.is_empty() => DocRuns::Skipped("--coins"),
        TestRunner::Run if rejected => DocRuns::Blocked,
        TestRunner::Run => DocRuns::Run(limits),
    };
    let tested = Tested {
        idx,
        around: around.as_ref(),
        sources,
        own: &own,
        docs: Docs {
            cases: &cases,
            runs,
            layout,
        },
    };
    let ran = match runner {
        TestRunner::Native => run_tests(tested, chosen, out, err, |name, path, err| {
            native_test(idx, name, path, sources, err)
        }),
        TestRunner::Run | TestRunner::Explore => {
            let explore = runner == TestRunner::Explore;
            // Kept outcomes of an accepted program's runs, never of explorations.
            let memo = match (explore, &around) {
                (false, None) => outcomes::Memo::new(idx, limits, an.kept_key()),
                _ => None,
            };
            run_tests(tested, chosen, out, err, |name, path, _| {
                Ok(interpreted_test(
                    idx,
                    name,
                    path,
                    explore,
                    budget,
                    limits,
                    sources,
                    memo.as_ref(),
                ))
            })
        }
    };
    match rejected {
        true => Exit::Diagnostics,
        false => ran,
    }
}

/// How one test ended, worst last: `weir test` exits with the worst one's code.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TestEnd {
    /// Every run ended in an outcome value.
    Passed,
    /// A run or the exploration's budget ran out first, and no run failed.
    Inconclusive,
    /// A run ended in an unwind or a halt.
    Failed,
    /// A run ended in a violation (or, never on a checked program, ill-formed).
    Violation(Exit),
    /// A doc test's program does not check as its block says it does.
    Refused,
}

impl TestEnd {
    fn of_run(r: &interp::RunResult) -> TestEnd {
        match r {
            interp::RunResult::Outcome {
                outcome: interp::Outcome::Value(_),
                ..
            } => TestEnd::Passed,
            interp::RunResult::Outcome { .. } => TestEnd::Failed,
            interp::RunResult::Inconclusive { .. } => TestEnd::Inconclusive,
            interp::RunResult::Violation(_) | interp::RunResult::IllFormed(_) => {
                TestEnd::Violation(r.exit_code())
            }
        }
    }

    /// A doc test's end, from the exit `judge` gives it.
    fn of_doc(exit: Exit) -> TestEnd {
        match exit {
            Exit::Ok => TestEnd::Passed,
            Exit::Inconclusive => TestEnd::Inconclusive,
            Exit::Diagnostics => TestEnd::Refused,
            Exit::Violation | Exit::IllFormed => TestEnd::Violation(exit),
            _ => TestEnd::Failed,
        }
    }

    fn of_exploration(ex: &Exploration) -> TestEnd {
        let failed = (ex.outcomes.iter()).any(|(o, ..)| !matches!(o, interp::Outcome::Value(_)));
        match (&ex.stopped, ex.exit_code()) {
            (Some(s), _) => TestEnd::Violation(s.reason.exit_code()),
            _ if failed => TestEnd::Failed,
            (None, Exit::Ok) => TestEnd::Passed,
            (None, _) => TestEnd::Inconclusive,
        }
    }

    /// A native test binary's `--report` run: its outcome line is the run's outcome, as `weir
    /// run` prints one (`outcome: value …`, `unwind`, `halt`, or `inconclusive` for a deadlock
    /// or the simulated device's memory limit), and its exit status the one that outcome ends
    /// with (`native::report_status`); a binary that ends otherwise (a signal) failed.
    fn of_native(out: &Output) -> TestEnd {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let accounted = crate::native::report_status(&stdout) == out.status.code();
        match stdout.lines().find_map(|l| l.strip_prefix("outcome: ")) {
            Some(r) if accounted && r.starts_with("value ") => TestEnd::Passed,
            Some(r) if accounted && r.starts_with("inconclusive ") => TestEnd::Inconclusive,
            _ => TestEnd::Failed,
        }
    }

    fn exit(self) -> Exit {
        match self {
            TestEnd::Passed => Exit::Ok,
            TestEnd::Inconclusive => Exit::Inconclusive,
            TestEnd::Failed => Exit::Failed,
            TestEnd::Violation(code) => code,
            TestEnd::Refused => Exit::Diagnostics,
        }
    }
}

/// One test's end, what its run printed, and, explored, how many paths it ran.
type TestRun = (TestEnd, String, Option<usize>);

/// The program `weir test` runs the tests of: what their runs read, and, when it has errors,
/// which tests they leave clean (`runnable`).
#[derive(Clone, Copy)]
struct Tested<'t, 'a> {
    idx: &'t Index<'a>,
    around: Option<&'t Around<'a>>,
    sources: &'t SourceMap,
    /// Whether a test at that span is one of the program's own package's.
    own: &'t dyn Fn(Span) -> bool,
    /// The doc tests of its own files, and whether they run.
    docs: Docs<'t>,
}

/// A doc test of the program `weir test` tests (`doc::doctest`): how its line names it
/// (`geo::area (geo.weir:3)`), where its program is loaded from, and its file as shown.
struct DocCase {
    shown: String,
    entry: String,
    file: String,
    test: DocTest,
}

/// The doc tests of the program `weir test` tests, and the layout their failures' diagnostics
/// are printed in.
#[derive(Clone, Copy)]
struct Docs<'t> {
    cases: &'t [DocCase],
    runs: DocRuns,
    layout: Layout,
}

/// Whether `weir test` runs the doc tests: each once on the interpreter within these limits,
/// none in a program with errors, or none under this flag, whose runs are not `weir run`'s.
#[derive(Clone, Copy)]
enum DocRuns {
    Run(Limits),
    Blocked,
    Skipped(&'static str),
}

/// The doc tests of the program's own files (`Packages::own`), file by file in program order,
/// each loaded from an entry beside its file's modules: at its package's root, else in its
/// file's directory, named `main.weir` (`main_.weir` when a file of that name is there).
fn doc_cases(an: &Analysis, packages: &Packages) -> Vec<DocCase> {
    use crate::surface::Loader as _;
    let Some(el) = an.elaboration() else {
        return Vec::new();
    };
    let sources = an.sources();
    let mut out = Vec::new();
    // std is never the program's own, though `Packages::own` reads that from the program, which
    // a program with errors may not have.
    let own = |f: &&crate::surface::SourceFile| {
        packages.own(an, f.id) && !crate::stdlib::is_std(std::path::Path::new(&f.name))
    };
    for f in (el.files.iter()).filter(own) {
        let Some(text) = sources.text(f.id) else {
            continue;
        };
        let path = std::path::Path::new(&f.name);
        let dir = path.parent().unwrap_or(std::path::Path::new(""));
        let module = match f.module.is_empty() {
            false => f.module.join("::"),
            true => (path.file_stem()).map_or_else(String::new, |s| s.to_string_lossy().into()),
        };
        let tests = crate::doc::doctest::tests(text, &module);
        if tests.is_empty() {
            continue;
        }
        // A tree's own copy of std (`weir test std/map.weir`) is the std package on disk: its
        // doc tests load from the directory above it, where `use std::…` names the embedded std
        // alone, as a program outside std does.
        // (`p.root` may be relative, `.` inside `std/`, so the directory above is `p.root/..`.)
        let root = crate::package::FsLoader
            .package(dir)
            .map(|p| match p.name.as_str() {
                crate::stdlib::NAME => p.root.join(".."),
                _ => p.root,
            });
        // From `.` the entry would read `./main.weir` and its imports `./x.weir`, where `weir
        // run main.weir` prints `x.weir`.
        let at = root.as_deref().unwrap_or(dir);
        let at = at.strip_prefix(".").unwrap_or(at);
        let mut stem = "main".to_string();
        while at.join(format!("{stem}.weir")).exists() {
            stem.push('_');
        }
        let entry = (at.join(format!("{stem}.weir")))
            .to_string_lossy()
            .into_owned();
        let file = sources.name(f.id);
        out.extend(tests.into_iter().map(|test| DocCase {
            shown: format!("{} ({file}:{})", test.item, test.line),
            entry: entry.clone(),
            file: file.to_string(),
            test,
        }));
    }
    out
}

/// `weir test`: runs each `#[test]` of the program's own files (`Packages::own`: its package's,
/// never a dependency's) with `run`, in program order, and prints `test <name>: ok` or its
/// result; a failing test does not stop the others (systems.md §13.1). In a program with errors
/// a test whose reach they touch is not run, and its line says which error blocks it. `run`
/// answers an exit code instead when the test cannot be run at all, which ends the command (a
/// test outside the native slice, a failed clang). Under a filter only the tests whose printed
/// name contains one of its texts run, and the summary counts the others. Each test runs with
/// the choices `coins` gives its printed name, else on its default path; a filter no test
/// matches, and a name that is no test or one the filter leaves out, exit 2 before any test runs.
/// Then the doc tests (`judge`), each printing `doc <name>: ok` or its failure,
/// counted in the summary unless `docs` skips them, which it then says.
fn run_tests(
    Tested {
        idx,
        around,
        sources,
        own,
        docs,
    }: Tested<'_, '_>,
    Chosen { coins, filter }: Chosen<'_>,
    out: &mut dyn Write,
    err: &mut dyn Write,
    mut run: impl FnMut(&str, &CoinPath, &mut dyn Write) -> Result<TestRun, Exit>,
) -> Exit {
    // The tests the program declares: those its Core W holds, then those its elaboration removed.
    let kept = (idx.program().fns.iter())
        .filter(|f| f.test && own(f.span))
        .map(|f| {
            let name = f.name.as_str();
            let shown = sources.surface_name(name).unwrap_or(name);
            (shown, Listed::Kept(name, f.span.item))
        });
    let removed = (around.into_iter())
        .flat_map(|a| a.removed_tests())
        .filter(|r| own(r.at))
        .map(|r| (r.path.as_str(), Listed::Removed(r.blocked)));
    let all: Vec<(&str, Listed<'_>)> = kept.chain(removed).collect();
    let selected = |s: &str| filter.is_empty() || filter.iter().any(|f| s.contains(f.as_str()));
    let tests: Vec<(&str, Listed<'_>)> =
        (all.iter().copied()).filter(|(s, _)| selected(s)).collect();
    let doc_tests: Vec<&DocCase> = (docs.cases.iter()).filter(|d| selected(&d.shown)).collect();
    if !filter.is_empty() && tests.is_empty() && doc_tests.is_empty() {
        let _ = writeln!(err, "weir: `--filter` matches no test of the program");
        return Exit::Refused;
    }
    if let Some((n, _)) = coins
        .iter()
        .find(|(n, _)| tests.iter().all(|(s, _)| s != n))
    {
        let _ = match all.iter().any(|(s, _)| s == n) {
            true => writeln!(
                err,
                "weir: `--coins` names test `{n}`, which `--filter` leaves out"
            ),
            false => writeln!(
                err,
                "weir: `--coins` names `{n}`, which is no test of the program"
            ),
        };
        return Exit::Refused;
    }
    let mut verdicts = around.map(|a| {
        let items: Vec<ItemId> = (tests.iter())
            .filter_map(|(_, l)| match l {
                Listed::Kept(_, i) => Some(*i),
                Listed::Removed(_) => None,
            })
            .collect();
        a.verdicts(&items).into_iter()
    });
    let mut worst = TestEnd::Passed;
    let default = CoinPath::default();
    let (mut passed, mut not_run) = (0, 0);
    for &(shown, listed) in &tests {
        let verdict = match listed {
            Listed::Removed(b) => Verdict::NotRun(b),
            Listed::Kept(..) => (verdicts.as_mut()).map_or(Verdict::Runs, |v| {
                v.next().expect("a verdict per kept test")
            }),
        };
        let name = match (verdict, listed) {
            (Verdict::NotRun(b), _) => {
                let a = around.expect("a test is blocked only around errors");
                let _ = writeln!(out, "test {shown}: not run: {}", blocked(a, b, sources));
                not_run += 1;
                continue;
            }
            (Verdict::Runs, Listed::Kept(name, _)) => name,
            (Verdict::Runs, Listed::Removed(_)) => unreachable!("a removed test is blocked"),
        };
        let path = coins.iter().find(|(n, _)| n == shown);
        let (end, text, paths) = match run(name, path.map_or(&default, |(_, p)| p), err) {
            Ok(r) => r,
            Err(code) => return code,
        };
        worst = worst.max(end);
        let _ = match (end, paths) {
            (TestEnd::Passed, None) => writeln!(out, "test {shown}: ok"),
            (TestEnd::Passed, Some(n)) => writeln!(out, "test {shown}: ok, {n} paths"),
            _ => writeln!(
                out,
                "test {shown}: FAILED\n  {}",
                text.replace('\n', "\n  ")
            ),
        };
        passed += usize::from(end == TestEnd::Passed);
    }
    let mut listed = tests.len();
    let mut docs_listed = 0;
    match docs.runs {
        DocRuns::Skipped(_) => {}
        DocRuns::Blocked => {
            for d in &doc_tests {
                let _ = writeln!(out, "doc {}: not run: the program has errors", d.shown);
            }
            not_run += doc_tests.len();
            docs_listed = doc_tests.len();
        }
        DocRuns::Run(limits) => {
            for d in &doc_tests {
                let at = Placement {
                    entry: &d.entry,
                    file: &d.file,
                    layout: docs.layout,
                };
                let loader = &crate::package::FsLoader;
                let judged = judge(&d.test, &at, loader, limits);
                let end = TestEnd::of_doc(judged.exit);
                worst = worst.max(end);
                let _ = match end {
                    TestEnd::Passed => writeln!(out, "doc {}: ok", d.shown),
                    _ => writeln!(
                        out,
                        "doc {}: FAILED\n  {}",
                        d.shown,
                        judged.report.trim_end().replace('\n', "\n  ")
                    ),
                };
                passed += usize::from(end == TestEnd::Passed);
            }
            docs_listed = doc_tests.len();
        }
    }
    listed += docs_listed;
    let doc = match docs_listed {
        0 => String::new(),
        d => format!(" ({d} doc)"),
    };
    let _ = write!(
        out,
        "{listed} tests{doc}: {passed} passed, {} failed",
        listed - passed - not_run
    );
    if not_run > 0 {
        let _ = write!(out, ", {not_run} not run");
    }
    if let DocRuns::Skipped(flag) = docs.runs
        && !doc_tests.is_empty()
    {
        let _ = write!(out, ", {} doc tests not run under {flag}", doc_tests.len());
    }
    let filtered = all.len() + docs.cases.len() - tests.len() - doc_tests.len();
    let _ = match filter.is_empty() {
        true => writeln!(out),
        false => writeln!(out, ", {filtered} filtered out"),
    };
    worst.exit()
}

/// A test the program declares: one its Core W holds, by its Core W name and item, or one the
/// elaboration removed, with what blocks it.
#[derive(Clone, Copy)]
enum Listed<'t> {
    Kept(&'t str, ItemId),
    Removed(Blocked),
}

/// Why a test is not run, as its line says: the error that blocks it, and the item it reaches
/// that error through.
fn blocked(around: &Around<'_>, b: Blocked, sources: &SourceMap) -> String {
    let item = |i: ItemId| {
        let n = around.name(i);
        sources.surface_name(n).unwrap_or(n)
    };
    match (around.cause(b.cause), b.through) {
        (Cause::Error { code, at }, Through::Program) => format!(
            "the program has an error no test runs around: {} at {at}",
            code.name()
        ),
        (Cause::Error { code, at }, Through::Itself) => {
            format!("it has an error: {} at {at}", code.name())
        }
        (Cause::Error { code, at }, Through::Item(i)) => format!(
            "it reaches `{}`, which has an error: {} at {at}",
            item(i),
            code.name()
        ),
        (Cause::BodyLeftOut, Through::Itself) => {
            "the errors above left it without its body".to_string()
        }
        (Cause::BodyLeftOut, Through::Item(i)) => format!(
            "it reaches `{}`, which the errors above left without its body",
            item(i)
        ),
        (Cause::Removed, Through::Itself) => "the errors above removed it".to_string(),
        (Cause::Removed, Through::Program) => {
            "the errors above removed declarations, so a name may resolve to another item"
                .to_string()
        }
        (Cause::BodyLeftOut, Through::Program) | (Cause::Removed, Through::Item(_)) => {
            unreachable!("a body left out is an item's, a removal the program's")
        }
    }
}

/// How a kept run ended, from a test's end; `None` for an end no run has.
fn kept_end(end: TestEnd) -> Option<outcomes::End> {
    Some(match end {
        TestEnd::Passed => outcomes::End::Passed,
        TestEnd::Inconclusive => outcomes::End::Inconclusive,
        TestEnd::Failed => outcomes::End::Failed,
        TestEnd::Violation(Exit::Violation) => outcomes::End::Violation,
        TestEnd::Violation(Exit::IllFormed) => outcomes::End::IllFormed,
        TestEnd::Violation(_) | TestEnd::Refused => return None,
    })
}

/// A test's end, from how its kept run ended.
fn test_end(end: outcomes::End) -> TestEnd {
    match end {
        outcomes::End::Passed => TestEnd::Passed,
        outcomes::End::Inconclusive => TestEnd::Inconclusive,
        outcomes::End::Failed => TestEnd::Failed,
        outcomes::End::Violation => TestEnd::Violation(Exit::Violation),
        outcomes::End::IllFormed => TestEnd::Violation(Exit::IllFormed),
    }
}

/// Runs (or explores) test `name` on the interpreter as the entry of its own run, `coins` its
/// first choices. A run `memo` keeps is read back instead (under debug assertions, run aside
/// and compared), else kept once it ends.
#[expect(
    clippy::too_many_arguments,
    reason = "one test's run and where it is kept"
)]
fn interpreted_test(
    idx: &Index<'_>,
    name: &str,
    coins: &CoinPath,
    explore: bool,
    budget: ExploreBudget,
    limits: Limits,
    sources: &SourceMap,
    memo: Option<&outcomes::Memo<'_, '_>>,
) -> TestRun {
    if explore {
        let ex = interp::explore(idx, name, limits, budget, Reduction::None, None);
        let text = sources.show(&ex).to_string();
        return (TestEnd::of_exploration(&ex), text, Some(ex.paths));
    }
    let key = memo.and_then(|m| Some((m, m.key(name, coins)?)));
    let kept = key.as_ref().and_then(|(m, k)| m.kept(k));
    if let Some(k) = &kept
        && !cfg!(debug_assertions)
    {
        return (test_end(k.end), k.text.clone(), None);
    }
    let r = interp::run_path(idx, name, limits, Forced::Path(coins), None).0;
    let ran = interp::Compiled(&r, Some("weir test --native"));
    let text = sources.show(&ran).to_string();
    let end = TestEnd::of_run(&r);
    match (kept, key, kept_end(end)) {
        (Some(k), _, ended) => {
            let shown = (ended != Some(outcomes::End::Passed)).then_some(text.as_str());
            let read = (k.end != outcomes::End::Passed).then_some(k.text.as_str());
            assert_eq!(
                (Some(k.end), read),
                (ended, shown),
                "the kept run of test `{name}` differs from its run"
            );
        }
        (None, Some((m, k)), Some(ended)) => m.keep(&k, ended, &text),
        (None, _, _) => {}
    }
    (end, text, None)
}

/// `weir test --native`: builds test `name` as a native binary's entry (`-O0`) and runs it once,
/// as its binary runs: on `WEIR_DEVICE`'s backend, with no fuel limit, `coins` its first
/// choices (the binary's `--coins`). A test outside the native slice exits 2 and a clang or I/O
/// failure 7, as `weir build` does, and no later test runs.
fn native_test(
    idx: &Index<'_>,
    name: &str,
    coins: &CoinPath,
    sources: &SourceMap,
    err: &mut dyn Write,
) -> Result<TestRun, Exit> {
    match crate::native::run_test(idx, sources, name, coins, BuildOpts::O0) {
        Ok(out) => {
            let end = TestEnd::of_native(&out);
            let mut text = String::from_utf8_lossy(&out.stdout)
                .trim_end_matches('\n')
                .to_string();
            // A status the outcome line does not account for (a signal) is shown, with stderr.
            if crate::native::report_status(&text).is_none_or(|s| out.status.code() != Some(s)) {
                let stderr = String::from_utf8_lossy(&out.stderr);
                text = format!("{text}\n{}\n{}", out.status, stderr.trim_end());
            }
            Ok((end, text, None))
        }
        Err(BuildError::OutsideSlice(reason)) => {
            let shown = sources.surface_name(name).unwrap_or(name);
            let _ = writeln!(
                err,
                "test {shown}: outside the native slice: {}",
                sources.show(&reason)
            );
            Err(Exit::Refused)
        }
        Err(e) => Err(toolchain(e, sources, err)),
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache;
    use crate::surface::{LoadOptions, NoFiles, Partial, StdLoad};

    /// `weir test`'s load of a program.
    const OPTS: LoadOptions = LoadOptions {
        headers: false,
        library: false,
        imports: false,
        std: StdLoad::Reached,
        partial: Partial::Dropped,
        blessing: false,
    };

    /// Test `ta` passes, `tf` halts.
    const SRC: &str = "\
fn b() -> Int { 2 }
fn main() -> Int { b() }
#[test]
fn ta() { let _ = b(); }
#[test]
fn tf() with Panic { if b() == 2 { Panic.panic(\"two\") } }
";

    /// Runs test `name` of `SRC` twice with its outcome kept in a fresh directory, after
    /// `before` has had the memo and the test's key: each run's end, and the end kept.
    fn kept_runs(
        name: &str,
        before: impl FnOnce(&outcomes::Memo<'_, '_>, &outcomes::TestKey),
    ) -> ([TestEnd; 2], Option<outcomes::End>) {
        let tmp = cache::Scratch::in_temp(cache::SCRATCH).expect("scratch");
        let an = Analysis::load("t.weir", SRC, &NoFiles, OPTS);
        let idx = an.accepted().expect("accepted");
        let dir = tmp.path().to_path_buf();
        let memo =
            outcomes::Memo::new_in(&idx, Limits::DEFAULT, None, b"bin", dir, 0).expect("memo");
        let coins = CoinPath::default();
        let key = memo.key(name, &coins).expect("a key");
        before(&memo, &key);
        let budget = ExploreBudget::default();
        let run = || {
            interpreted_test(
                &idx,
                name,
                &coins,
                false,
                budget,
                Limits::DEFAULT,
                an.sources(),
                Some(&memo),
            )
            .0
        };
        let ends = [run(), run()];
        (ends, memo.kept(&key).map(|k| k.end))
    }

    /// A test's run is kept as it ended and read back with that end.
    #[test]
    fn a_kept_test_run_reads_back_as_it_ended() {
        let (ends, kept) = kept_runs("ta", |_, _| {});
        assert!(ends == [TestEnd::Passed; 2]);
        assert_eq!(kept, Some(outcomes::End::Passed));
    }

    /// Under debug assertions a kept run is run again and compared: one its run contradicts is
    /// weir's bug.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "the kept run of test `tf` differs from its run")]
    fn a_kept_run_its_run_contradicts_stops_a_debug_build() {
        kept_runs("tf", |memo, key| memo.keep(key, outcomes::End::Passed, ""));
    }

    /// Each ` at <line>:<col>` of a run's `outcome:` line is dropped, any other ` at ` kept.
    #[test]
    fn an_outcome_is_read_without_its_positions() {
        let text = "outcome: halt \"meet at noon\" at 3:14\ntrace: fatal:meet at noon\n";
        assert_eq!(
            outcome(text).as_deref(),
            Some("outcome: halt \"meet at noon\"")
        );
        assert_eq!(outcome("trace: \n"), None);
    }
}
