//! The self-hosted `weir` (`selfhost/weir.weir`) against the Rust one, as a user meets them: the
//! same words and exit status for every command line of tests/selfhost_tool.d/*.list
//! (scripts/selfhost_tool.py), `weir check` of the whole corpus among them, and the same answers
//! to every session of tests/lsp-sessions/ (scripts/lsp_replay.py). What differs still is listed in
//! tests/selfhost_tool.d/known and tests/lsp-sessions/known, and one that agrees fails
//! the whole run and is a note of a sample: the lists only shrink. `WEIR_BLESS=1` rewrites them.
//!
//! As the other suites of selfhost/, in no landing that leaves selfhost/ as it is. All command lines take over an hour of
//! eight cores, so every twentieth is judged unless `WEIR_SELFHOST_STEP` says otherwise, as `just
//! background` does.

#[path = "common/cases.rs"]
mod cases;
mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::path::Path;
use std::process::Command;

use common::{Scratch, blessing, jobs};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The self-hosted `weir`.
fn ours() -> String {
    text(&selfhost::ASM.program("weir"))
}

/// Runs `script` with `args`, its output this test's; it lists what differs on `DRIFT` lines.
fn judged(script: &str, args: &mut dyn Iterator<Item = String>) {
    let dir = Scratch::new("selfhost-tool");
    let mut cmd = Command::new("python3");
    cmd.current_dir(root())
        .env("TMPDIR", dir.path())
        .arg(script)
        .args(args);
    let status = cmd.status().expect("run python3");
    assert!(status.success(), "{script}: {status}");
}

fn text(p: &Path) -> String {
    p.to_str().expect("a UTF-8 path").to_string()
}

#[test]
fn answers_every_command_line_as_weir_does() {
    let (first, step) = selfhost::sample();
    let (first, step) = (first.to_string(), step.to_string());
    let jobs = jobs().to_string();
    let args = [
        ["--ours", &ours()],
        ["--weir", env!("CARGO_BIN_EXE_weir")],
        ["--jobs", &jobs],
        ["--first", &first],
        ["--step", &step],
        ["--known", "tests/selfhost_tool.d/known"],
        ["--show", "20"],
    ];
    let bless = blessing().then(|| "--bless".to_string());
    judged(
        "scripts/selfhost_tool.py",
        &mut args.concat().into_iter().map(String::from).chain(bless),
    );
}

#[test]
fn answers_every_session_as_weir_lsp_does() {
    let sessions = common::case_files_ext(root(), "tests/lsp-sessions", "json");
    assert!(!sessions.is_empty(), "no session");
    let jobs = jobs().to_string();
    let before = ["--jobs", &jobs, "--known", "tests/lsp-sessions/known"];
    let bless = blessing().then(|| "--bless".to_string());
    let note = (selfhost::sample().1 != 1).then(|| "--note".to_string());
    let after = [
        "--".to_string(),
        ours(),
        "lsp".to_string(),
        "--".to_string(),
        env!("CARGO_BIN_EXE_weir").to_string(),
        "lsp".to_string(),
    ];
    judged(
        "scripts/lsp_replay.py",
        &mut (before.into_iter().map(String::from))
            .chain(bless)
            .chain(note)
            .chain(sessions.iter().map(|s| text(s)))
            .chain(after),
    );
}

/// The command lines of tests/cases/ (tests/cases.rs), but those of the list.
#[test]
fn answers_the_cases_as_they_say() {
    let weir = selfhost::ASM.program("weir");
    cases::as_they_say(&weir, "tests/cases/self.known", cases::Blesses::List);
}
