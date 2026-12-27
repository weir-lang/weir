//! The cases of tests/cases/, command lines and what `weir` answers them, judged by
//! selfhost/cases.weir (selfhost/gate/cases.weir says how one is written).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;

use super::common::{Scratch, blessing, jobs};

/// The judge, built by the Rust `weir`.
static JUDGE: LazyLock<Scratch> = LazyLock::new(|| {
    let dir = Scratch::new("cases");
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["build", "selfhost/cases.weir", "-o"])
        .arg(dir.join("cases"))
        .output()
        .expect("run weir");
    assert!(out.status.success(), "selfhost/cases.weir: {out:?}");
    dir
});

/// The cases of `named`, or all, that `weir` fails, each with its first difference; `bless` writes
/// what it answers into them.
fn failing(weir: &Path, named: &[&str], bless: bool) -> Vec<(String, String)> {
    let out = Command::new(JUDGE.join("cases"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .arg("--weir")
        .arg(weir)
        .args(["--jobs", &jobs().to_string()])
        .args(bless.then_some("--bless"))
        .args(named)
        .output()
        .expect("run the judge");
    let said = String::from_utf8_lossy(&out.stdout);
    let judged = said.trim_end().ends_with(" cases pass");
    assert!(
        judged && matches!(out.status.code(), Some(0 | 1)),
        "{out:?}"
    );
    // A difference may be of more than one line: a case's starts with its path.
    (said.lines().filter(|l| l.starts_with("tests/cases/")))
        .filter_map(|l| {
            let (path, _) = l.split_once(".case:")?;
            Some((format!("{path}.case"), l.to_string()))
        })
        .collect()
}

/// What `WEIR_BLESS=1` rewrites: the cases that fail and are not listed, or the list.
#[allow(dead_code, reason = "a suite blesses one of the two")]
pub enum Blesses {
    Cases,
    List,
}

/// Fails unless `weir` answers every case as it says but those `known` lists, a path a line with
/// ` ?` where it fails in some runs alone. The list only shrinks: one that passes fails too. A line
/// `<part>: <case>` is of another part of the gate in Weir (selfhost/gate/known.weir).
pub fn as_they_say(weir: &Path, known: &str, blesses: Blesses) {
    let at = Path::new(env!("CARGO_MANIFEST_DIR")).join(known);
    let list = std::fs::read_to_string(&at).expect("read the list");
    let other = |l: &str| l.starts_with('#') || l.contains(": ");
    let lines = || list.lines().filter(|l| !other(l));
    let may: BTreeSet<&str> = lines().filter_map(|l| l.strip_suffix(" ?")).collect();
    let known_to: BTreeSet<&str> = lines().filter(|l| !l.ends_with(" ?")).collect();
    let mut failed = failing(weir, &[], false);
    failed.retain(|(case, _)| !may.contains(case.as_str()));
    let cases: BTreeSet<&str> = failed.iter().map(|(case, _)| case.as_str()).collect();
    if blessing() {
        let new: Vec<&str> = cases.difference(&known_to).copied().collect();
        match blesses {
            Blesses::Cases if new.is_empty() => {}
            Blesses::Cases => _ = failing(weir, &new, true),
            Blesses::List => {
                let head = list.lines().filter(|l| other(l));
                let may = lines().filter(|l| l.ends_with(" ?"));
                let mut rest: Vec<&str> = cases.iter().copied().chain(may).collect();
                rest.sort_unstable();
                let text: Vec<&str> = head.chain(rest).collect();
                std::fs::write(at, text.join("\n") + "\n").expect("write the list");
            }
        }
        return;
    }
    let mut bad = 0;
    for (_, why) in (failed.iter()).filter(|(case, _)| !known_to.contains(case.as_str())) {
        eprintln!("DRIFT {why}");
        bad += 1;
    }
    for case in known_to.difference(&cases) {
        eprintln!("DRIFT {case}: it passes: take it out of {known}");
        bad += 1;
    }
    assert!(bad == 0, "{bad} cases are not as they say");
}
