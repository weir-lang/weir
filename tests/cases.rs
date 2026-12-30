//! What `weir` prints, writes and exits with for each command line of tests/cases/: explore's
//! summaries, the text of the diagnostics, packages, `weir doc`, `query`, `test`, `interface`. A
//! case says it itself (selfhost/gate/cases.weir), and `WEIR_BLESS=1` rewrites one. tests/cli.rs has
//! what no file of command lines can hold. A custom harness, one test a file, so a mutation pass
//! runs a mutant against the cases that reach it.

#[path = "common/cases.rs"]
mod cases;
mod common;

use std::path::Path;
use std::process::ExitCode;

use cases::Blesses;

/// Cases of which docs/ and the other implementation say another place than the Rust one does.
const KNOWN: &str = "tests/cases/rust.known";

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    let weir = Path::new(env!("CARGO_BIN_EXE_weir"));
    let mut names = cases::names();
    names.retain(|n| sel.selects(n));
    if sel.listed(names.iter().map(String::as_str)) {
        return ExitCode::SUCCESS;
    }
    if common::blessing() {
        cases::as_they_say(weir, KNOWN, Blesses::Cases);
        return ExitCode::SUCCESS;
    }
    if names.is_empty() {
        return ExitCode::from(u8::from(!sel.narrowed()));
    }
    let drift = cases::drift(weir, KNOWN, &names);
    for n in &names {
        match drift.get(n) {
            None => println!("ok   {n}"),
            // tests/cases/ordinary/ holds right programs, what people write: its verdicts are the
            // checker's to keep, never the case's to follow.
            Some(why) if n.starts_with("tests/cases/ordinary/") => {
                println!("FAIL {n}\n     an ordinary program is refused, or runs otherwise: {why}");
            }
            Some(why) => println!("FAIL {n}\n     {why}"),
        }
    }
    println!(
        "cases: {} passed, {} failed",
        names.len() - drift.len(),
        drift.len()
    );
    ExitCode::from(u8::from(!drift.is_empty()))
}
