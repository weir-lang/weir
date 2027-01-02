//! The self-hosted `weir` (`selfhost/weir.weir`) against the Rust one over every file of the sets: what
//! `weir check`, `interface`, `elaborate`, `kernel` and `query` say of a case, a module of std or an
//! example, each `@each` line of tests/selfhost_tool.d/*.list that only reads its file
//! (scripts/selfhost_tool.py `--files`), 20,000 of them, never a sample. What differs still is in
//! tests/selfhost_tool.d/known, which only shrinks; `WEIR_BLESS=1` rewrites the lines of this suite there.
//!
//! In a landing that moves a checker, a case or std, among its first suites: a case whose line nobody
//! had looked at stopped more landings than any other fault, and a sample of a twentieth let it wait
//! for the next one.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use common::{blessing, jobs};

#[test]
fn reads_every_file_as_weir_does() {
    let (ours, jobs) = (selfhost::ours(), jobs().to_string());
    let args = [
        "--files",
        "--ours",
        &ours,
        "--weir",
        env!("CARGO_BIN_EXE_weir"),
        "--jobs",
        &jobs,
        "--known",
        "tests/selfhost_tool.d/known",
        "--show",
        "20",
    ];
    let bless = blessing().then(|| "--bless".to_string());
    selfhost::judged(
        "scripts/selfhost_tool.py",
        &mut args.into_iter().map(String::from).chain(bless),
    );
}
