//! What `weir` prints, writes and exits with for each command line of tests/cases/: explore's
//! summaries, the text of the diagnostics, packages, `weir doc`, `query`, `test`, `interface`. A
//! case says it itself (selfhost/gate/cases.weir), and `WEIR_BLESS=1` rewrites one. tests/cli.rs has
//! what no file of command lines can hold.

#[path = "common/cases.rs"]
mod cases;
mod common;

use std::path::Path;

use cases::Blesses;

/// Cases of which docs/ and the other implementation say another place than the Rust one does.
const KNOWN: &str = "tests/cases/rust.known";

#[test]
fn every_case_is_answered_as_it_says() {
    cases::as_they_say(Path::new(env!("CARGO_BIN_EXE_weir")), KNOWN, Blesses::Cases);
}
