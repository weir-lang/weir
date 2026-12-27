//! The cases of tests/cases/, command lines and what `weir` answers them, judged by
//! selfhost/cases.weir (selfhost/gate/cases.weir says how one is written).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

use super::common::{Scratch, blessing, jobs};

/// What a mutation pass tells the `weir` of a test: which mutant it is, and where it writes what
/// it reaches (mutants/src/runtime.rs.in).
const MUTANT_VARS: [&str; 2] = ["WEIR_SCHEMA_MUTANT", "WEIR_SCHEMA_REACH"];

/// The judge, built by the Rust `weir`, no mutant of it, and kept for the next process: a mutation
/// pass runs one a case.
static JUDGE: LazyLock<PathBuf> = LazyLock::new(|| {
    let (root, weir) = (
        Path::new(env!("CARGO_MANIFEST_DIR")),
        env!("CARGO_BIN_EXE_weir"),
    );
    let mut key = DefaultHasher::new();
    let made = std::fs::metadata(weir).expect("weir's binary");
    (made.len(), made.modified().expect("a file's time")).hash(&mut key);
    for f in files(&root.join("selfhost"), "weir") {
        std::fs::read(&f).expect("read the judge").hash(&mut key);
        f.hash(&mut key);
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cases-judge");
    std::fs::create_dir_all(&dir).expect("the judge's directory");
    let lock = std::fs::File::create(dir.join("lock")).expect("the judge's lock");
    lock.lock().expect("lock the judge");
    let judge = dir.join(format!("{:016x}", key.finish()));
    if !judge.is_file() {
        for old in std::fs::read_dir(&dir).expect("list the judges").flatten() {
            if old.file_name() != "lock" {
                let _ = std::fs::remove_file(old.path());
            }
        }
        let new = dir.join("new");
        let mut build = Command::new(weir);
        for v in MUTANT_VARS {
            build.env_remove(v);
        }
        let out = (build.current_dir(root))
            .args(["build", "selfhost/cases.weir", "-o"])
            .arg(&new)
            .output()
            .expect("run weir");
        assert!(out.status.success(), "selfhost/cases.weir: {out:?}");
        std::fs::rename(new, &judge).expect("name the judge");
    }
    judge
});

/// The files under `dir` of extension `ext`, sorted.
fn files(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let (mut found, mut dirs) = (Vec::new(), vec![dir.to_path_buf()]);
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).expect("list a directory") {
            let e = e.expect("an entry");
            let kind = e.file_type().expect("its kind");
            if kind.is_dir() {
                dirs.push(e.path());
            } else if e.path().extension().is_some_and(|x| x == ext) {
                found.push(e.path());
            }
        }
    }
    found.sort();
    found
}

/// Each case, by its path in the repository, sorted.
#[allow(dead_code, reason = "tests/selfhost_tool.rs judges them all")]
pub fn names() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    (files(&root.join("tests/cases"), "case").iter())
        .map(|f| f.strip_prefix(root).expect("below it").to_str())
        .map(|f| f.expect("a UTF-8 name").to_string())
        .collect()
}

/// `weir` as a mutation pass runs it: a script that gives it the variables of `MUTANT_VARS`, which
/// the judge hides from the commands of a case, and a cache of its own in `dir`, where the judge's
/// would answer for what the mutant or the recording is to run. `None` outside a pass.
fn mutated(weir: &Path, dir: &Scratch) -> Option<PathBuf> {
    let quoted = |s: &str| format!("'{}'", s.replace('\'', r"'\''"));
    let mut set = String::new();
    for v in MUTANT_VARS {
        if let Ok(value) = std::env::var(v) {
            writeln!(set, "export {v}={}", quoted(&value)).expect("a string");
        }
    }
    if set.is_empty() {
        return None;
    }
    let text = |p: &Path| quoted(p.to_str().expect("a UTF-8 path"));
    let script = format!(
        "#!/bin/sh\n{set}[ \"$XDG_CACHE_HOME\" != \"$WEIR_ROOT/target/cases\" ] || export XDG_CACHE_HOME={}\nexec {} \"$@\"\n",
        text(&dir.join("cache")),
        text(weir),
    );
    let at = dir.join("weir");
    std::fs::write(&at, script).expect("write the script");
    let made = Command::new("chmod").arg("+x").arg(&at).status();
    assert!(made.expect("run chmod").success());
    Some(at)
}

/// The cases of `named`, or all, that `weir` fails, each with its first difference; `bless` writes
/// what it answers into them.
fn failing(weir: &Path, named: &[&str], bless: bool) -> Vec<(String, String)> {
    let own = Scratch::new("cases");
    let out = Command::new(&*JUDGE)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .arg("--weir")
        .arg(mutated(weir, &own).as_deref().unwrap_or(weir))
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

/// Of the cases `names`, those `weir` answers otherwise than they say, or than `known` says
/// (`as_they_say`), each with why.
#[allow(dead_code, reason = "tests/selfhost_tool.rs judges them all")]
pub fn drift(weir: &Path, known: &str, names: &[String]) -> BTreeMap<String, String> {
    let list = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(known))
        .expect("read the list");
    let listed: BTreeSet<&str> = list.lines().collect();
    let named: Vec<&str> = names.iter().map(String::as_str).collect();
    let mut failed: BTreeMap<String, String> = failing(weir, &named, false).into_iter().collect();
    failed.retain(|n, _| !listed.contains(format!("{n} ?").as_str()));
    for &n in named.iter().filter(|n| listed.contains(*n)) {
        if failed.remove(n).is_none() {
            let why = format!("it passes: take it out of {known}");
            failed.insert(n.to_string(), why);
        }
    }
    failed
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
