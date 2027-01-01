//! docs/core-examples.md stays exact: every ```w block (Core W) followed by a ```text block,
//! saved as `ex.w` and run as `weir run ex.w`, prints that text (stdout and stderr together).
//! docs/tutorial.md likewise, its programs surface files saved as `main.weir` (notes included)
//! beside the module files of the ` ```weir <path> ` blocks before them; a ` ```text ` block is
//! the `weir run` output of the program before it, ` ```text unchecked ` its `--unchecked` run,
//! ` ```text interface ` its `weir interface` and ` ```text query <kind> <target> ` its `weir
//! query`. The programs in `examples/` print the `//> ` lines that close each file, and
//! `examples/pkg/README.md`'s ceiling error is the one its edit gives. The package `wgrep/` passes
//! its tests under `weir test` and `weir test --native`.
//!
//! Each output is what `weir::cli` prints for the command; trailing whitespace on each line is
//! ignored because the docs cannot show the `trace: ` of an empty trace.
//!
//! A case-per-worker harness (`common::run_cases`, as tests/corpus.rs): one case per program
//! and check, `<path> (footer)` and `(conform)` for each example (a docs/core-examples.md
//! program is `docs/core-examples.md:<line>`), `docs/tutorial.md:<line> (outputs)` for each
//! tutorial program, `wgrep/<module>.weir (native tests)` for each module of `wgrep/` with tests,
//! and each check over the whole by its name (`readme_programs_are_checked`);
//! `--list`, `--exact` and `--fail-fast` as libtest's.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use common::block;
use weir::Analysis;
use weir::check::Rule;
use weir::cli::{self, Command, Gate, IfaceMode, TestRunner};
use weir::coins::CoinPath;
use weir::conform::Walk;
use weir::diagnostics::Layout;
use weir::doc::doctest::{footer, same_output};
use weir::exit::Exit;
use weir::interp::{self, ExploreBudget, Limits, StopOn};
use weir::package::{FsLoader, Packages};
use weir::por::Reduction;
use weir::query::Query;
use weir::surface::{LoadOptions, Loader, StdLoad};

/// What `cmd` prints for the analysed program, stdout and stderr together.
fn printed(an: &Analysis, cmd: &Command) -> cli::Printed {
    cli::printed(an, &Packages::default(), cmd, Layout::Human)
}

/// `weir run`, checked or not, its first choices `coins`, tracing its steps when `trace`, with
/// its fuel (`Limits::RUN_FUEL`).
fn run(gate: Gate, coins: CoinPath, trace: bool) -> Command {
    Command::Run {
        gate,
        coins,
        explain: false,
        trace: trace.then_some(u64::MAX),
        limits: Limits {
            fuel: Limits::RUN_FUEL,
            ..Limits::default()
        },
    }
}

/// What `weir run ex.w` prints for `src`.
fn render(src: &str) -> String {
    printed(
        &Analysis::new("ex.w", src),
        &run(Gate::Checked, CoinPath::default(), false),
    )
    .text
}

/// What `weir run <path>` prints for `src`.
fn render_file(path: &str, src: &str) -> String {
    let an = Analysis::load(path, src, &FsLoader, Default::default());
    printed(&an, &run(Gate::Checked, CoinPath::default(), false)).text
}

struct Example {
    line: usize,
    program: String,
    expected: String,
}

fn examples(doc: &str) -> Vec<Example> {
    let lines: Vec<&str> = doc.lines().collect();
    let mut out = Vec::new();
    for p in common::examples_md_programs(doc) {
        let mut j = p.end;
        while lines.get(j).is_some_and(|l| l.trim().is_empty()) {
            j += 1;
        }
        let Some((expected, _)) = block(&lines, j, "text") else {
            panic!(
                "docs/core-examples.md:{}: a ```w block needs a ```text block after it",
                p.line
            );
        };
        out.push(Example {
            line: p.line,
            program: p.src,
            expected,
        });
    }
    out
}

fn examples_md_outputs_are_exact() {
    let doc = common::examples_md();
    let exs = examples(&doc);
    assert!(
        !exs.is_empty(),
        "no ```w + ```text pairs in docs/core-examples.md"
    );
    let fails: Vec<String> = common::par_map(&exs, |ex| {
        let got = render(&ex.program);
        (!same_output(&got, &ex.expected)).then(|| {
            format!(
                "docs/core-examples.md:{}: expected\n{}\ngot\n{got}",
                ex.line, ex.expected
            )
        })
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(
        fails.is_empty(),
        "{} of {} examples drifted:\n{}",
        fails.len(),
        exs.len(),
        fails.join("\n\n")
    );
}

/// The command a ` ```text … ` block of the tutorial shows the output of, for the program before
/// it: ` ```text ` `weir run main.weir`, ` ```text unchecked ` its `--unchecked` run, ` ```text
/// explore ` `weir explore` (` ```text explore --stop-on-failure ` with that flag), ` ```text
/// coins <path> ` `weir run --coins <path>` (` ```text explain <path> ` with `--explain-path`),
/// ` ```text trace [<path>] ` `weir run --coins <path> --trace-steps` (steps then result), the
/// path as `weir explore` prints it (`coins::CoinPath`), ` ```text
/// interface ` `weir interface`, ` ```text query <kind> <target> ` `weir query <kind> <target>`
/// and ` ```text test ` `weir test main.weir`, which loads the program as a library.
fn shows(info: &str) -> Option<Command> {
    let mut words = info.split_whitespace();
    let coins = |c: Option<&str>| -> CoinPath {
        CoinPath::parse(c.unwrap_or("")).expect("a tutorial block takes a `--coins` path")
    };
    Some(
        match (words.next()?, words.next(), words.next(), words.next()) {
            ("text", None, ..) => run(Gate::Checked, CoinPath::default(), false),
            ("text", Some("unchecked"), None, _) => {
                run(Gate::Unchecked, CoinPath::default(), false)
            }
            ("text", Some("explore"), flag @ (None | Some("--stop-on-failure")), None) => {
                Command::Explore {
                    gate: Gate::Checked,
                    budget: ExploreBudget::default(),
                    limits: Limits::default(),
                    reduction: Reduction::None,
                    conform: false,
                    stop_on: if flag.is_some() {
                        StopOn::Failure
                    } else {
                        StopOn::Violation
                    },
                }
            }
            ("text", Some("coins"), Some(c), None) => run(Gate::Checked, coins(Some(c)), false),
            ("text", Some("explain"), Some(c), None) => Command::Run {
                gate: Gate::Checked,
                coins: coins(Some(c)),
                explain: true,
                trace: None,
                limits: Limits::default(),
            },
            ("text", Some("trace"), c, None) => run(Gate::Checked, coins(c), true),
            ("text", Some("interface"), None, _) => Command::Interface(IfaceMode::Print),
            ("text", Some("test"), None, _) => Command::Test {
                runner: TestRunner::Run,
                budget: ExploreBudget::default(),
                limits: Limits::default(),
                coins: Vec::new(),
                filter: Vec::new(),
            },
            ("text", Some("query"), Some(kind), Some(target)) => {
                Command::Query(Query::parse(kind, target).expect("a tutorial query parses"))
            }
            _ => return None,
        },
    )
}

/// A tutorial program's files: `main.weir` and the module files (` ```weir <path> ` blocks)
/// before it.
struct Files(BTreeMap<String, String>);

impl Loader for Files {
    fn load(&self, path: &Path) -> Option<String> {
        self.0.get(path.to_str()?).cloned()
    }
}

/// A tutorial program (opening at `line`) and the output blocks after it: each block's line,
/// command and text.
struct Program {
    line: usize,
    files: Files,
    shows: Vec<(usize, Command, String)>,
}

/// The programs of docs/tutorial.md, each with its output blocks.
fn tutorial_programs() -> Vec<Program> {
    let doc =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/tutorial.md"))
            .expect("read docs/tutorial.md");
    let lines: Vec<&str> = doc.lines().collect();
    let mut modules = BTreeMap::new();
    let mut programs: Vec<Program> = Vec::new();
    let mut module_after_program = false;
    let mut i = 0;
    while i < lines.len() {
        // A lesson's module files serve every program after them in that lesson, and no other
        // (playground/web/play/markdown.js reads them the same way).
        if lines[i].starts_with("# ") || lines[i].starts_with("## ") {
            assert!(
                !module_after_program,
                "docs/tutorial.md:{}: module files after the lesson's last program",
                i + 1
            );
            modules.clear();
        }
        let Some((info, body, end)) = common::fence(&lines, i) else {
            i += 1;
            continue;
        };
        let body = body + "\n";
        match info.split_once(' ') {
            None if info == "weir" => {
                let mut files = modules.clone();
                files.insert("main.weir".to_string(), body);
                programs.push(Program {
                    line: i + 1,
                    files: Files(files),
                    shows: Vec::new(),
                });
                module_after_program = false;
            }
            Some(("weir", path)) => {
                modules.insert(path.to_string(), body);
                module_after_program = true;
            }
            _ => {
                let cmd = shows(info).unwrap_or_else(|| {
                    panic!("docs/tutorial.md:{}: unknown block `{info}`", i + 1)
                });
                let program = programs.last_mut().unwrap_or_else(|| {
                    panic!("docs/tutorial.md:{}: output before any program", i + 1)
                });
                program.shows.push((i + 1, cmd, body));
            }
        }
        i = end;
    }
    assert!(
        !module_after_program,
        "docs/tutorial.md: module files after the last program"
    );
    programs
}

/// Each output block after a tutorial program is what its command prints for the program; a
/// program shows at least one.
fn shows_its_outputs(p: &Program) -> Result<(), String> {
    if p.shows.is_empty() {
        return Err("a program with no output block".to_string());
    }
    let main = &p.files.0["main.weir"];
    let an = Analysis::new_surface("main.weir", main, &p.files);
    // `weir test` loads the program as a library: it needs no `main`.
    let lib = Analysis::load(
        "main.weir",
        main,
        &p.files,
        LoadOptions {
            headers: false,
            library: true,
            imports: false,
            std: StdLoad::Reached,
            partial: weir::surface::Partial::Dropped,
            blessing: false,
        },
    );
    let fails: Vec<String> = (p.shows.iter())
        .filter_map(|(at, shows, expected)| {
            let an = match shows {
                Command::Test { .. } => &lib,
                // A query answers from the whole-std load, as the playground's does.
                Command::Query(_) => an.whole_std(&p.files),
                _ => &an,
            };
            let got = printed(an, shows).text;
            (!same_output(&got, expected))
                .then(|| format!("docs/tutorial.md:{at}: expected\n{expected}\ngot\n{got}"))
        })
        .collect();
    match fails.is_empty() {
        true => Ok(()),
        false => Err(fails.join("\n\n")),
    }
}

/// The command an example's footer is the output of: `weir run`, unless a `//$ ` line names
/// another as a tutorial block does (`//$ explore --stop-on-failure`). `//$ run` and `//$ check`
/// are `weir run` too, which prints a rejected program's diagnostics as `weir check` does.
fn footer_command(src: &str) -> Command {
    match src.lines().find_map(|l| l.strip_prefix("//$ ")) {
        None | Some("run" | "check") => run(Gate::Checked, CoinPath::default(), false),
        Some(c) => shows(&format!("text {c}"))
            .unwrap_or_else(|| panic!("`//$ {c}` names no command a footer can show")),
    }
}

/// docs/reference.md cannot drift from the language: each ` ```weir ` block is a program whose
/// closing `//> ` lines are what `weir run` prints for it (`weir test` for one with no `main`),
/// beside the ` ```weir <path> ` module files written before it under the same `## ` heading.
fn reference_examples_print_their_footers() {
    doc_examples_print_their_footers("docs/reference.md", 40);
}

/// docs/idioms.md holds to the same: an idiom whose program stops checking or printing what it
/// says fails here, so the page changes with the language.
fn idiom_examples_print_their_footers() {
    doc_examples_print_their_footers("docs/idioms.md", 7);
}

/// The programs of `doc` (each `main.weir` beside the module files written before it under
/// its `## ` heading), by the line each opens at.
fn doc_programs(doc: &str) -> Vec<(usize, Files)> {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(doc))
        .unwrap_or_else(|e| panic!("read {doc}: {e}"));
    let lines: Vec<&str> = text.lines().collect();
    let mut modules = BTreeMap::new();
    let mut programs: Vec<(usize, Files)> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].starts_with("## ") {
            modules.clear();
        }
        let Some((info, body, end)) = common::fence(&lines, i) else {
            i += 1;
            continue;
        };
        match info.split_once(' ') {
            None if info == "weir" => {
                let mut files = modules.clone();
                files.insert("main.weir".to_string(), body + "\n");
                programs.push((i + 1, Files(files)));
            }
            Some(("weir", path)) => {
                modules.insert(path.to_string(), body + "\n");
            }
            _ => {}
        }
        i = end;
    }
    programs
}

/// The programs of `doc`, at least `least` of them, each printing its footer.
fn doc_examples_print_their_footers(doc: &str, least: usize) {
    let programs = doc_programs(doc);
    assert!(programs.len() >= least, "{doc}: its programs");
    let fails: Vec<String> = common::par_map(&programs, |(line, files)| {
        let main = &files.0["main.weir"];
        let expected = footer(main).unwrap_or_default();
        let has_main = main.lines().any(|l| l.starts_with("fn main("));
        let (an, cmd) = if has_main {
            let an = Analysis::new_surface("main.weir", main, files);
            (an, shows("text").expect("a run"))
        } else {
            let options = LoadOptions {
                headers: false,
                library: true,
                imports: false,
                std: StdLoad::Reached,
                partial: weir::surface::Partial::Dropped,
                blessing: false,
            };
            let an = Analysis::load("main.weir", main, files, options);
            (an, shows("text test").expect("a test run"))
        };
        let got = printed(&an, &cmd).text;
        (expected.is_empty() || !same_output(&got, &expected))
            .then(|| format!("{doc}:{line}: expected\n{expected}\ngot\n{got}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// An example, by its path from the repository root (a docs/core-examples.md program by
/// `docs/core-examples.md:<line>`), and its text.
type Source = (String, String);

/// Each program of `common::example_files`, with its text.
fn example_programs() -> Vec<Source> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<Source> = (common::example_files("w").into_iter())
        .chain(common::surface_example_files())
        .map(|f| {
            let src = std::fs::read_to_string(&f).expect("read example");
            (
                f.strip_prefix(root).unwrap_or(&f).display().to_string(),
                src,
            )
        })
        .collect();
    assert!(!files.is_empty(), "no programs in examples/");
    files
}

/// An example prints the `//> ` lines that close it: its `weir run` output, which for a
/// rejected program (`examples/bugs/`) is what `weir check` prints, or the output of the
/// command its `//$ ` line names (`footer_command`). A file without them is a library (the http
/// server and its clients, the store), which has no `main` and must be rejected for that alone.
fn prints_its_footer((path, src): &Source) -> Result<(), String> {
    if !src.lines().any(|l| l.starts_with("//>")) {
        let an = Analysis::new_surface(path, src, &FsLoader);
        let has_main = an
            .program()
            .is_ok_and(|p| p.fns.iter().any(|f| f.name == "main"));
        let rules: Vec<Rule> = an
            .report()
            .map_or(vec![], |r| r.diags.iter().map(|d| d.rule).collect());
        return match !has_main && rules == [Rule::Name] {
            true => Ok(()),
            false => Err(format!("expected only a missing `main`, got {rules:?}")),
        };
    }
    let expected = footer(src).unwrap_or_default();
    let an = Analysis::load(path, src, &FsLoader, Default::default());
    let got = printed(&an, &footer_command(src)).text;
    match same_output(&got, &expected) {
        true => Ok(()),
        false => Err(format!("expected\n{expected}\ngot\n{got}")),
    }
}

/// Each program holding `#[test]`s passes them under `weir test`: those of `common::example_files`,
/// and every other under `examples/` and `bench/`, found and not listed, so that none is forgotten.
/// Its footer is what `weir run` prints, and a file without one is checked only for its missing
/// `main`, which hides any later rejection: examples/raft/core_test.weir sat rejected by
/// R-UnusedCap, its tests never run.
fn example_tests_pass() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::surface_example_files();
    for dir in ["examples", "bench"] {
        common::programs_under(&root.join(dir), &mut files);
    }
    files.sort();
    files.dedup();
    let tested: Vec<PathBuf> = (files.into_iter())
        .filter(|f| std::fs::read_to_string(f).is_ok_and(|s| s.contains("#[test]")))
        .collect();
    assert!(!tested.is_empty(), "no example holds a `#[test]`");
    let fails: Vec<String> = common::par_map(&tested, |f| {
        let path = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let src = std::fs::read_to_string(f).expect("read example");
        let options = LoadOptions {
            headers: false,
            library: true,
            imports: false,
            std: StdLoad::Reached,
            partial: weir::surface::Partial::Dropped,
            blessing: false,
        };
        let an = Analysis::load(&path, &src, &FsLoader, options);
        let got = printed(&an, &shows("text test").expect("a test run")).text;
        let passed = (got.lines().last()).is_some_and(|l| l.ends_with(" passed, 0 failed"));
        (!passed).then(|| format!("{path}:\n{got}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// An accepted example or docs/core-examples.md program runs only where its check ran code:
/// each path, up to 64 of them, is a walk of the check's run-order graph (`weir::conform`).
fn conforms((path, src): &Source) -> Result<(), String> {
    let an = Analysis::new_surface(path, src, &FsLoader);
    // The report and the run-order graph from one check pass.
    if an.run_graph().is_err() {
        return Ok(());
    }
    let Some(idx) = an.accepted() else {
        return Ok(());
    };
    let mut walk = Walk::default();
    let budget = ExploreBudget::paths(64);
    interp::explore(
        &idx,
        "main",
        Limits::default(),
        budget,
        Reduction::None,
        Some(&mut walk),
    );
    common::conforms(&an, &walk)
}

/// The SQLite program's handles are linear (examples/ffi/sqlite/sqlite.weir): without a
/// statement's `finalize`, the connection's `close` or a transaction's `commit`, it is R-Linear.
fn sqlite_example_leaves_no_handle_open() {
    let path = "examples/ffi/sqlite/sqlite.weir";
    let src = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(path))
        .expect("read sqlite.weir");
    let second = "    };\n    report(\"second\"";
    let (commit, no_commit) = (
        format!("        Ok(commit(tx))\n{second}"),
        format!("        Ok(OK)\n{second}"),
    );
    for (cut, keep) in [
        ("    finalize(c, s);\n    n\n", "    n\n"),
        ("    close(c);\n", ""),
        (commit.as_str(), no_commit.as_str()),
    ] {
        assert!(src.contains(cut), "{path}: no `{cut}`");
        let an = Analysis::new_surface(path, &src.replacen(cut, keep, 1), &FsLoader);
        let rules: Vec<Rule> =
            (an.report()).map_or(vec![], |r| r.diags.iter().map(|d| d.rule).collect());
        assert_eq!(rules, [Rule::Linear], "{path} without `{}`", cut.trim());
    }
}

/// design.md §1 ("A taste") cannot drift from the language: each of its ` ```weir <path> `
/// blocks is a verbatim run of lines of the program at `<path>` (`tests/taste/`, `examples/` or
/// an accepted surface corpus case), one block per §1 subsection. A program with `//> ` lines
/// prints them; one without (a corpus case) checks with no diagnostic.
fn design_taste_excerpts_are_checked_programs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let doc = std::fs::read_to_string(root.join("docs/design.md")).expect("read docs/design.md");
    let lines: Vec<&str> = doc.lines().collect();
    let start = (lines.iter().position(|l| *l == "## 1. A taste")).expect("design.md §1");
    let end = (lines[start + 1..].iter().position(|l| l.starts_with("## ")))
        .map_or(lines.len(), |e| start + 1 + e);
    let mut excerpts: Vec<(usize, &str, Vec<&str>)> = Vec::new();
    let mut subsections = 0;
    let mut i = start;
    while i < end {
        if lines[i].starts_with("### 1.") {
            subsections += 1;
        }
        if let Some(info) = lines[i].strip_prefix("```weir") {
            let path = info.trim();
            assert!(
                !path.is_empty(),
                "docs/design.md:{}: a §1 example names the program it is taken from",
                i + 1
            );
            let body_end = (lines[i + 1..].iter().position(|l| l.starts_with("```")))
                .map(|e| i + 1 + e)
                .unwrap_or_else(|| panic!("docs/design.md:{}: unclosed block", i + 1));
            excerpts.push((i + 1, path, lines[i + 1..body_end].to_vec()));
            i = body_end;
        }
        i += 1;
    }
    assert_eq!(
        excerpts.len(),
        subsections,
        "design.md §1: one checked excerpt per subsection"
    );
    let fails: Vec<String> = common::par_map(&excerpts, |(line, path, body)| {
        let src = std::fs::read_to_string(root.join(path))
            .unwrap_or_else(|e| panic!("docs/design.md:{line}: {path}: {e}"));
        let file: Vec<&str> = src.lines().collect();
        if !file
            .windows(body.len().max(1))
            .any(|w| w == body.as_slice())
        {
            return Some(format!(
                "docs/design.md:{line}: the example is not a verbatim excerpt of {path}"
            ));
        }
        if src.lines().any(|l| l.starts_with("//>")) {
            let expected = footer(&src).unwrap_or_default();
            let got = render_file(path, &src);
            return (!same_output(&got, &expected))
                .then(|| format!("{path}: expected\n{expected}\ngot\n{got}"));
        }
        let an = Analysis::new_surface(path, &src, &FsLoader);
        let check = printed(&an, &Command::Check { explain: None });
        (check.exit != Exit::Ok).then(|| format!("{path} (docs/design.md:{line}): {}", check.text))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// README.md cannot drift from the language: each of its ` ```rust <path> ` blocks is a verbatim
/// run of lines of the program at `<path>`; the ` ```text ` block right after one is what `weir
/// run <path>` prints, and a block with none names a file that checks as a library. The fence
/// says `rust` because GitHub's Linguist knows no Weir and Rust's highlighting fits its syntax.
fn readme_programs_are_checked() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let doc = std::fs::read_to_string(root.join("README.md")).expect("read README.md");
    let lines: Vec<&str> = doc.lines().collect();
    let close = |from: usize| {
        (lines[from..].iter().position(|l| l.starts_with("```")))
            .map(|e| from + e)
            .unwrap_or_else(|| panic!("README.md:{from}: unclosed block"))
    };
    let mut programs: Vec<(usize, &str, Vec<&str>, Option<String>)> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        assert!(
            !lines[i].starts_with("```weir"),
            "README.md:{}: fence Weir code as ```rust <path>, which GitHub highlights",
            i + 1
        );
        if let Some(info) = lines[i].strip_prefix("```rust") {
            let path = info.trim();
            assert!(
                !path.is_empty(),
                "README.md:{}: a program names the file it is taken from",
                i + 1
            );
            let end = close(i + 1);
            let body = lines[i + 1..end].to_vec();
            let mut next = end + 1;
            while lines.get(next).is_some_and(|l| l.trim().is_empty()) {
                next += 1;
            }
            let output = (lines.get(next) == Some(&"```text")).then(|| {
                let out_end = close(next + 1);
                let text = lines[next + 1..out_end].join("\n");
                next = out_end + 1;
                text
            });
            programs.push((i + 1, path, body, output));
            i = next;
        } else {
            i += 1;
        }
    }
    assert!(programs.len() >= 3, "README.md: the tour's programs");
    let fails: Vec<String> = common::par_map(&programs, |(line, path, body, output)| {
        let src = std::fs::read_to_string(root.join(path))
            .unwrap_or_else(|e| panic!("README.md:{line}: {path}: {e}"));
        let file: Vec<&str> = src.lines().collect();
        if !file
            .windows(body.len().max(1))
            .any(|w| w == body.as_slice())
        {
            return Some(format!(
                "README.md:{line}: the program is not a verbatim excerpt of {path}"
            ));
        }
        match output {
            Some(expected) => {
                let got = render_file(path, &src);
                (!same_output(&got, expected))
                    .then(|| format!("README.md:{line}: {path}: expected\n{expected}\ngot\n{got}"))
            }
            None => {
                let check = Command::Check { explain: None };
                let an = Analysis::load(path, &src, &FsLoader, check.load_options(true));
                let out = printed(&an, &check);
                (out.exit != Exit::Ok).then(|| format!("README.md:{line}: {path}: {}", out.text))
            }
        }
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

/// The tutorial's module files that `examples/` holds cannot drift from them: each ` ```weir
/// <name> ` block of the table is a verbatim run of lines of its example, which may keep a header
/// comment above it. Lesson 21's `echo.weir` is its own module, not `examples/echo.weir`.
fn tutorial_modules_are_their_examples() {
    const COPIES: [(&str, &str); 6] = [
        ("http.weir", "examples/http/http.weir"),
        ("clients.weir", "examples/http/clients.weir"),
        ("bank.weir", "examples/bank/bank.weir"),
        ("store.weir", "examples/kvstore/store.weir"),
        ("checkout.weir", "examples/durable/checkout.weir"),
        ("world.weir", "examples/durable/world.weir"),
    ];
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let doc =
        std::fs::read_to_string(root.join("docs/tutorial.md")).expect("read docs/tutorial.md");
    let lines: Vec<&str> = doc.lines().collect();
    let fails: Vec<String> = (COPIES.iter())
        .filter_map(|(name, path)| {
            let fence = format!("```weir {name}");
            let opens: Vec<usize> = (0..lines.len()).filter(|&i| lines[i] == fence).collect();
            let [open] = opens[..] else {
                return Some(format!("docs/tutorial.md: {} blocks `{fence}`, want 1", opens.len()));
            };
            let end = (lines[open + 1..].iter().position(|l| l.starts_with("```")))
                .map(|e| open + 1 + e)
                .unwrap_or_else(|| panic!("docs/tutorial.md:{}: unclosed block", open + 1));
            let body = &lines[open + 1..end];
            let src = std::fs::read_to_string(root.join(path))
                .unwrap_or_else(|e| panic!("docs/tutorial.md:{}: {path}: {e}", open + 1));
            let file: Vec<&str> = src.lines().collect();
            (!file.windows(body.len().max(1)).any(|w| w == body)).then(|| {
                format!(
                    "docs/tutorial.md:{}: the `{name}` block is not a verbatim run of lines of {path}",
                    open + 1
                )
            })
        })
        .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// `examples/pkg/`: the application runs as its footer says, through the real binary (a package
/// tree is read from its manifests); and `README.md`'s walk-through is exact: with `square`
/// replaced by the README's ```weir block and the interface re-blessed, `weir check` prints the
/// README's ```text block, the R-Ceiling error.
fn pkg_example_runs_and_its_readme_ceiling_error_is_exact() {
    use common::OutputWithin;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let weir = |cwd: &Path, args: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(cwd)
            .args(args)
            .output_within(common::RUN_LIMIT)
            .expect("run weir");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    let main = "examples/pkg/shop/main.weir";
    let src = std::fs::read_to_string(root.join(main)).expect("read the application");
    let expected = footer(&src).unwrap_or_default();
    assert!(
        same_output(&weir(root, &["run", main]), &expected),
        "{main}: expected\n{expected}"
    );

    let readme = std::fs::read_to_string(root.join("examples/pkg/README.md")).expect("README");
    let lines: Vec<&str> = readme.lines().collect();
    let block_of = |lang: &str| {
        (0..lines.len())
            .find_map(|i| block(&lines, i, lang))
            .unwrap_or_else(|| panic!("examples/pkg/README.md: no ```{lang} block"))
            .0
    };
    let (edit, expected) = (block_of("weir"), block_of("text"));
    let scratch = common::Scratch::new("examples-pkg");
    for file in [
        "geometry/weir.pkg",
        "geometry/area.weir",
        "geometry/area.iface",
        "shop/weir.pkg",
        "shop/main.weir",
    ] {
        let to = scratch.join("examples/pkg").join(file);
        std::fs::create_dir_all(to.parent().expect("a parent")).expect("mkdir");
        std::fs::copy(root.join("examples/pkg").join(file), to).expect("copy");
    }
    let lib = scratch.join("examples/pkg/geometry/area.weir");
    let area = std::fs::read_to_string(&lib).expect("read the library");
    let from = area.find("pub fn square").expect("`square` in area.weir");
    let to = from + area[from..].find("\n}\n").expect("`square`'s end") + 3;
    let edited = format!("{}{edit}\n{}", &area[..from], &area[to..]);
    std::fs::write(&lib, edited).expect("write the library");
    let blessed = weir(
        scratch.path(),
        &["interface", "--bless", "examples/pkg/geometry/area.weir"],
    );
    assert_eq!(blessed, "wrote examples/pkg/geometry/area.iface\n");
    let got = weir(scratch.path(), &["check", main]);
    assert!(
        same_output(&got, &expected),
        "expected\n{expected}\ngot\n{got}"
    );
}

/// The package `wgrep/` is accepted as the program it builds (`weir check wgrep/main.weir`, which
/// holds `main` to the `app` ceiling as `weir test` does not), and passes every `#[test]` of its
/// modules under `weir test`: `weir test <dir>` runs those of every module of the package.
/// `passes_natively` runs them built.
fn wgrep_tests_pass() {
    use common::OutputWithin;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tests: usize = sources(&["wgrep"]).iter().map(tests_in).sum();
    assert!(tests > 0, "wgrep/ holds no `#[test]`");
    let checked = std::process::Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root)
        .args(["check", "wgrep/main.weir"])
        .output_within(common::RUN_LIMIT)
        .expect("run weir check");
    assert!(
        checked.status.success() && checked.stdout == b"ok\n",
        "weir check wgrep/main.weir: expected `ok`, got\n{}{}",
        String::from_utf8_lossy(&checked.stdout),
        String::from_utf8_lossy(&checked.stderr)
    );
    all_pass(&["test", "wgrep"], tests).unwrap_or_else(|e| panic!("{e}"));
}

/// How many `#[test]`s the module holds.
fn tests_in((_, src): &Source) -> usize {
    src.matches("#[test]").count()
}

/// Every `#[test]` of `wgrep/`'s module `m` passes built natively. Each is a build of the whole
/// program, most of the package's test time, so each module is a case of its own with a
/// `TOOL_LIMIT` of its own.
fn passes_natively(m: &Source) -> Result<(), String> {
    let name = m.0.trim_end_matches(".weir").replace('/', "::");
    let filter = format!("{name}::");
    all_pass(
        &["test", "--native", "--filter", &filter, "wgrep"],
        tests_in(m),
    )
}

/// `weir <args>`, a `weir test`, runs `tests` tests, which all pass.
fn all_pass(args: &[&str], tests: usize) -> Result<(), String> {
    use common::OutputWithin;
    // A filtered run goes on with how many it left out.
    let want = format!("{tests} tests: {tests} passed, 0 failed");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(args)
        .output_within(common::TOOL_LIMIT)
        .map_err(|e| format!("weir {}: {e}", args.join(" ")))?;
    let got =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    if out.status.success() && got.lines().any(|l| l.starts_with(&want)) {
        return Ok(());
    }
    Err(format!(
        "weir {}: expected `{want}`, got\n{got}",
        args.join(" ")
    ))
}

/// What `weir check` warns of in `an` (design decision 91), each as it prints it.
fn warnings_of(an: &Analysis) -> Vec<String> {
    (weir::diagnostics::collect(an, weir::diagnostics::Scope::Check).iter())
        .filter(|d| !d.is_error())
        .map(|d| {
            format!(
                "{}:{}: {}: {}",
                d.primary.file,
                d.primary.line,
                d.code.name(),
                d.message
            )
        })
        .collect()
}

/// The tests/std warnings kept on purpose, by program, each as the rule and the start of its
/// message: a function no root reaches that another suite swaps in as `main` (tests/native.rs,
/// tests/cli.rs, tests/std.rs), or a helper only such an entry calls; io_write's `cursor`,
/// which shows `std::fs::Writer` in scope beside the effect `Write`; and search_torn_record's
/// unread checksum `c`, the bug tests/std.rs `storage_bugs_found_by_search` fixes by reading it.
const MEANT_UNUSED: &[(&str, &[&str])] = &[
    (
        "tests/std/calendar.weir",
        &["S-UnusedItem: function `full_range`"],
    ),
    (
        "tests/std/float_exponents.weir",
        &["S-UnusedItem: function `long`"],
    ),
    (
        "tests/std/hash_sha.weir",
        &["S-UnusedItem: function `million`"],
    ),
    (
        "tests/std/io_write.weir",
        &["S-UnusedItem: function `cursor`"],
    ),
    (
        "tests/std/num_i8.weir",
        &["S-UnusedItem: function `exhaustive`"],
    ),
    (
        "tests/std/num_isqrt.weir",
        &["S-UnusedItem: function `exhaustive`"],
    ),
    (
        "tests/std/num_u8.weir",
        &["S-UnusedItem: function `exhaustive`"],
    ),
    (
        "tests/std/search_lost_update.weir",
        &[
            "S-UnusedItem: function `bump_split`",
            "S-UnusedItem: function `bump_whole`",
            "S-UnusedItem: function `locked`",
            "S-UnusedItem: function `rmw`",
            "S-UnusedItem: function `cas`",
            "S-UnusedItem: function `split`",
            "S-UnusedItem: function `whole`",
            "S-UnusedItem: function `bumped_then_added`",
            "S-UnusedItem: function `bumped`",
            "S-UnusedItem: function `added`",
            "S-UnusedItem: function `added_twice`",
        ],
    ),
    (
        "tests/std/search_torn_record.weir",
        &["S-UnusedVar: unused variable `c`"],
    ),
    (
        "tests/std/search_lost_wakeup.weir",
        &["S-UnusedItem: function `fixed`"],
    ),
    (
        "tests/std/ucd_tables.weir",
        &[
            "S-UnusedItem: function `ranges`",
            "S-UnusedItem: function `every`",
            "S-UnusedItem: function `classes`",
        ],
    ),
    (
        "tests/std/unicode.weir",
        &["S-UnusedItem: function `every`"],
    ),
    (
        "tests/std/width_tables.weir",
        &["S-UnusedItem: function `every`"],
    ),
];

/// std, the programs of `examples/`, tests/std and wgrep/, and the documents' programs
/// write nothing that does nothing (`S-UnusedVar`, `S-UnusedImport`, `S-UnusedMut`,
/// `S-UnusedItem`, `S-Match`'s unreached arm; design decision 91, v3.58), so the next unused
/// import fails the edit loop here: each std module checked alone as a library, each example,
/// tests/std file, wgrep/main.weir with the modules it loads, and each program of
/// docs/tutorial.md, docs/reference.md and docs/idioms.md, as `weir run` loads it, or as a
/// library without a `main`. A program whose shown output prints a warning (an example's footer,
/// a tutorial block) pins it there on purpose, and `MEANT_UNUSED` pins the tests/std warnings
/// kept on purpose. selfhost/'s are tests/selfhost_programs.rs's, a minute's load each.
#[derive(Clone, Copy)]
enum Quiet {
    /// A std module, checked alone as a library.
    Module,
    /// An example, unless its footer pins a warning.
    Example,
    /// A tests/std or wgrep/ program, warning of exactly what `MEANT_UNUSED` pins.
    Program,
}

/// A document's program checked for warnings (`Quiet`): where it opens, its files, and whether
/// its shown output pins a warning.
struct DocProgram<'f> {
    at: String,
    files: &'f Files,
    pinned: bool,
}

/// How `weir check` loads a library.
fn library() -> LoadOptions {
    LoadOptions {
        headers: false,
        library: true,
        imports: false,
        std: StdLoad::Reached,
        partial: weir::surface::Partial::Dropped,
        blessing: false,
    }
}

/// How `src` is loaded to be checked for warnings: as `weir run` loads it, or as a library
/// without a `main`.
fn as_run(src: &str) -> LoadOptions {
    match src.lines().any(|l| l.starts_with("fn main(")) {
        true => LoadOptions::default(),
        false => library(),
    }
}

/// `Err` listing `warned` unless it is empty.
fn none(warned: Vec<String>) -> Result<(), String> {
    match warned.is_empty() {
        true => Ok(()),
        false => Err(warned.join("\n")),
    }
}

/// The program warns of nothing it does not pin (`Quiet`).
fn warns_of_nothing((path, src): &Source, quiet: Quiet) -> Result<(), String> {
    none(match quiet {
        Quiet::Module => warnings_of(&Analysis::load(path, src, &FsLoader, library())),
        Quiet::Example if footer(src).is_some_and(|f| f.contains("warning[")) => Vec::new(),
        Quiet::Example => warnings_of(&Analysis::load(path, src, &FsLoader, as_run(src))),
        Quiet::Program => {
            let an = Analysis::load(path, src, &FsLoader, as_run(src));
            let meant = (MEANT_UNUSED.iter().find(|(p, _)| p == path)).map_or(&[][..], |m| m.1);
            let is_meant = |w: &String| meant.iter().any(|m| w.contains(m));
            let (kept, mut out): (Vec<String>, Vec<String>) =
                warnings_of(&an).into_iter().partition(is_meant);
            if kept.len() != meant.len() {
                out.push(format!("meant to warn of {meant:?}, warns of {kept:?}"));
            }
            out
        }
    })
}

/// The document's program warns of nothing its shown output does not pin (`Quiet`).
fn doc_warns_of_nothing(d: &DocProgram) -> Result<(), String> {
    if d.pinned {
        return Ok(());
    }
    let main = &d.files.0["main.weir"];
    let an = Analysis::load("main.weir", main, d.files, as_run(main));
    none(warnings_of(&an))
}

/// The `.weir` files of `paths`, each a directory or one file, by their path from the repository
/// root, sorted, with their text.
fn sources(paths: &[&str]) -> Vec<Source> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files: Vec<PathBuf> = (paths.iter())
        .flat_map(|p| match root.join(p) {
            f if f.is_file() => vec![f],
            _ => common::case_files_ext(root, p, "weir"),
        })
        .collect();
    files.sort();
    (files.into_iter())
        .map(|f| {
            let src = std::fs::read_to_string(&f).expect("read program");
            (
                f.strip_prefix(root).unwrap_or(&f).display().to_string(),
                src,
            )
        })
        .collect()
}

/// What one case checks: one of the suite's checks as a whole, or one program under one check.
enum Check<'p> {
    /// A check over the whole, which panics on a failure.
    Whole(fn()),
    Conform(&'p Source),
    Footer(&'p Source),
    Outputs(&'p Program),
    Warnings(&'p Source, Quiet),
    DocWarnings(&'p DocProgram<'p>),
    /// A module of `wgrep/` whose tests pass built natively.
    NativeTests(&'p Source),
}

struct Case<'p> {
    name: String,
    check: Check<'p>,
}

/// The checks over the whole, by name.
const WHOLE: [(&str, fn()); 10] = [
    (
        "examples_md_outputs_are_exact",
        examples_md_outputs_are_exact,
    ),
    (
        "reference_examples_print_their_footers",
        reference_examples_print_their_footers,
    ),
    (
        "idiom_examples_print_their_footers",
        idiom_examples_print_their_footers,
    ),
    ("example_tests_pass", example_tests_pass),
    (
        "sqlite_example_leaves_no_handle_open",
        sqlite_example_leaves_no_handle_open,
    ),
    (
        "design_taste_excerpts_are_checked_programs",
        design_taste_excerpts_are_checked_programs,
    ),
    ("readme_programs_are_checked", readme_programs_are_checked),
    (
        "tutorial_modules_are_their_examples",
        tutorial_modules_are_their_examples,
    ),
    (
        "pkg_example_runs_and_its_readme_ceiling_error_is_exact",
        pkg_example_runs_and_its_readme_ceiling_error_is_exact,
    ),
    ("wgrep_tests_pass", wgrep_tests_pass),
];

/// What the cases read, loaded once.
struct Inputs<'f> {
    examples: Vec<Source>,
    md: Vec<Source>,
    tutorial: &'f [Program],
    modules: Vec<Source>,
    programs: Vec<Source>,
    /// The modules of `wgrep/` that hold a `#[test]`.
    tested: Vec<Source>,
    docs: Vec<DocProgram<'f>>,
}

/// Every case, the costliest kinds first so the workers finish together.
fn cases<'p>(i: &'p Inputs<'p>) -> Vec<Case<'p>> {
    let case = |name: String, check| Case { name, check };
    let mut cases = Vec::new();
    // First what takes longest: a case started last runs on alone at the suite's end, and the
    // self-hosted compiler is several minutes' check on one thread.
    for p in &i.programs {
        let name = format!("{} (warnings)", p.0);
        cases.push(case(name, Check::Warnings(p, Quiet::Program)));
    }
    for m in &i.tested {
        let name = format!("{} (native tests)", m.0);
        cases.push(case(name, Check::NativeTests(m)));
    }
    for e in i.examples.iter().chain(&i.md) {
        cases.push(case(format!("{} (conform)", e.0), Check::Conform(e)));
    }
    for e in &i.examples {
        cases.push(case(format!("{} (footer)", e.0), Check::Footer(e)));
    }
    let quiet = (i.modules.iter().map(|m| (m, Quiet::Module))).chain(
        (i.examples.iter())
            .filter(|e| e.0.ends_with(".weir"))
            .map(|e| (e, Quiet::Example)),
    );
    for (s, q) in quiet {
        cases.push(case(format!("{} (warnings)", s.0), Check::Warnings(s, q)));
    }
    for d in &i.docs {
        cases.push(case(format!("{} (warnings)", d.at), Check::DocWarnings(d)));
    }
    for p in i.tutorial {
        let name = format!("docs/tutorial.md:{} (outputs)", p.line);
        cases.push(case(name, Check::Outputs(p)));
    }
    cases.extend((WHOLE.iter()).map(|&(name, f)| case(name.to_string(), Check::Whole(f))));
    cases
}

fn verdict(check: &Check) -> Result<(), String> {
    match check {
        Check::Whole(f) => {
            f();
            Ok(())
        }
        Check::Conform(e) => conforms(e),
        Check::Footer(e) => prints_its_footer(e),
        Check::Outputs(p) => shows_its_outputs(p),
        Check::Warnings(s, q) => warns_of_nothing(s, *q),
        Check::DocWarnings(d) => doc_warns_of_nothing(d),
        Check::NativeTests(m) => passes_natively(m),
    }
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    std::env::set_current_dir(env!("CARGO_MANIFEST_DIR")).expect("the manifest's directory");
    let tutorial = tutorial_programs();
    let pages: Vec<(&str, Vec<(usize, Files)>)> = ["docs/reference.md", "docs/idioms.md"]
        .map(|doc| (doc, doc_programs(doc)))
        .into();
    let mut docs: Vec<DocProgram> = Vec::new();
    for (doc, programs) in &pages {
        docs.extend(programs.iter().map(|(line, files)| DocProgram {
            at: format!("{doc}:{line}"),
            files,
            pinned: footer(&files.0["main.weir"]).is_some_and(|f| f.contains("warning[")),
        }));
    }
    docs.extend(tutorial.iter().map(|p| DocProgram {
        at: format!("docs/tutorial.md:{}", p.line),
        files: &p.files,
        pinned: p.shows.iter().any(|(_, _, text)| text.contains("warning[")),
    }));
    let inputs = Inputs {
        examples: example_programs(),
        md: (common::examples_md_programs(&common::examples_md()).into_iter())
            .map(|p| (format!("docs/core-examples.md:{}", p.line), p.src))
            .collect(),
        tutorial: &tutorial,
        modules: sources(&["std"]),
        programs: sources(&["tests/std", "wgrep/main.weir"]),
        tested: (sources(&["wgrep"]).into_iter())
            .filter(|m| tests_in(m) > 0)
            .collect(),
        docs,
    };
    let mut cases = cases(&inputs);
    cases.retain(|c| sel.selects(&c.name));
    if sel.listed(cases.iter().map(|c| c.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let unblessed = None::<fn(&Case) -> _>;
    let (pass, fail) = common::run_cases(&cases, |c| &c.name, unblessed, |c| verdict(&c.check));
    println!("\nexamples: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
