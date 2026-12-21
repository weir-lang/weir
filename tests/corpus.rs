//! Corpus runner: every case in `tests/corpus/{accept,reject}` must get exactly its verdict.
//!
//! - `reject/*.w`: `//~ ERROR <rule> @<line>`, where `<line>` is the user-file line of the
//!   diagnostic's primary span. The set of (rule, line) pairs the checker reports must equal the
//!   annotated set exactly; identical (rule, line) pairs are deduplicated on the checker side (a
//!   site reporting twice on one line is one pair), and a repeated annotation is itself an error.
//!   Every reject case is also run without the checker, over every `coin()` path, and that run
//!   must end in a category (outcome, violation, inconclusive, ill-formed), never a panic.
//!   `//~ UNCHECKED <violation monitor | inconclusive limit | ill-formed>` requires that
//!   category: the monitor guarding the property the rule protects must catch it dynamically. A
//!   violation or ill-formed run is the first one found over every `coin()` path; otherwise the
//!   category is the default path's.
//!   `//~ PARSE @<line>` instead makes the case a parse rejection: the parse must fail with
//!   its primary span on that user-file line (the message is not matched). A PARSE case carries
//!   no other annotation; without one, a parse error fails the case.
//! - `accept/*.w`: must check; every `coin()` path must end in the *outcome* category, and the
//!   default path must match `//~ OUTCOME` and `//~ TRACE` when present. `//~ EVERY <outcome>`
//!   requires every path to end in that outcome (scheduler choices included).
//!   `//~ OUTCOMES <o1 | o2 …>` requires the set of distinct outcomes over every explored path to
//!   equal the listed set. `//~ IO-FAULTS <n>` gives the explores and runs of that case at most
//!   `n` injected device faults per path (`Rare::IoFaults`), `//~ WEAK <n>` at most `n`
//!   weak-memory deviations (`Rare::Weak`, `weir explore --weak`).
//!
//! Cases run in parallel on every core, each on a large stack under `catch_unwind`; a panic fails
//! that case. Output is in file order.
//!
//! Environment:
//! - `WEIR_BLESS=1`: before checking, rewrite each reject file's ERROR lines to the reported
//!   (rule, line) set, in place of the first old ERROR line; other lines keep their order. Files
//!   that do not parse are left alone. The changed files are printed grouped by rule move
//!   (`{R-Edge} -> {R-Bound}`, or lines only), the list a decisions.md entry gives per cause.
//! - `WEIR_CORPUS_DIR=<dir>`: run the corpus in `<dir>` instead of `tests/corpus`.
//! - Arguments, libtest's protocol (`common::Selection`): `cargo test --test corpus -- <pat>…` runs
//!   only the cases whose `accept/<file>` or `reject/<file>` name contains one of the patterns
//!   (equals one, with `--exact`, which then reads those case files alone, never listing the
//!   directories); `--list` lists them, so cargo-nextest and cargo-gamma run cases one by one.
//!   Without patterns, finding no case fails. `--fail-fast` prints the first failure and ends the
//!   process there, as libtest's does, not waiting for the cases in flight.

mod common;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use common::{Move, bless_file, reported, user};
use weir::Analysis;

/// Rewrites a reject file's ERROR lines to what the checker reports; `Some` if it changed.
fn bless_case(path: &Path) -> Result<Option<Move>, String> {
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    // A file that does not parse has no diagnostics to bless; `run_case` reports it.
    let an = Analysis::new(&path.display().to_string(), &src);
    let Ok(report) = an.report() else {
        return Ok(None);
    };
    let sm = an.sources();
    bless_file(path, &src, sm, &reported(sm, &report.diags))
}

/// A `//~ PARSE @<line>` case: the parse fails with its primary span on `line`.
fn parse_case(an: &Analysis, line: u32) -> Result<(), String> {
    let sm = an.sources();
    match an.program() {
        Ok(_) => Err(format!("parsed; expected a parse error @{line}")),
        Err(e) if user(e.span()) && sm.loc(e.span()).line == line => Ok(()),
        Err(e) => Err(format!(
            "expected a parse error @{line}, got: {}",
            sm.show(e)
        )),
    }
}

fn run_case(path: &Path, accept: bool) -> Result<(), String> {
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let exp = common::annotations(&src, accept)?;
    let an = Analysis::new(&path.display().to_string(), &src);
    let sm = an.sources();
    if let common::Expect::Parse(line) = exp {
        return parse_case(&an, line);
    }
    let diags = &an.report().map_err(|e| sm.show(e).to_string())?.diags;
    common::judge(&an, exp, &reported(sm, diags), |s| !user(s))
}

/// A case: its `accept/<file>` or `reject/<file>` name, path, and whether it is in `accept/`.
type Case = (String, PathBuf, bool);

fn main() -> ExitCode {
    let root = std::env::var_os("WEIR_CORPUS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus"));
    let sel = common::Selection::from_args();
    let mut cases: Vec<Case> = Vec::new();
    match sel.exactly() {
        Some(names) => {
            for name in names.iter().filter(|n| sel.selects(n)) {
                if let Some(f) = common::case_file(&root, &["accept", "reject"], name, "w") {
                    cases.push((name.clone(), f, name.starts_with("accept/")));
                }
            }
            // The listing's order.
            cases.sort_unstable();
            cases.dedup();
        }
        None => {
            for (dir, accept) in [("accept", true), ("reject", false)] {
                for f in common::case_files(&root, dir) {
                    let name = format!("{dir}/{}", f.file_name().unwrap().to_string_lossy());
                    if sel.selects(&name) {
                        cases.push((name, f, accept));
                    }
                }
            }
        }
    }
    if sel.listed(cases.iter().map(|(n, ..)| n.as_str())) {
        return ExitCode::SUCCESS;
    }
    if cases.is_empty() && !sel.narrowed() {
        println!("FAIL no corpus cases in {}", root.display());
        return ExitCode::FAILURE;
    }
    let bless = |(_, f, accept): &Case| match accept {
        true => Ok(None),
        false => bless_case(f),
    };
    let (pass, fail) = common::run_cases(
        &cases,
        |(n, ..)| n,
        common::blessing().then_some(&bless),
        |(_, f, accept)| run_case(f, *accept),
    );
    println!("\ncorpus: {pass} passed, {fail} failed");
    if fail == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
