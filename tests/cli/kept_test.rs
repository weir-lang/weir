//! The kept test outcome (decision 15004): `weir test` keeps how each interpreted `#[test]` of
//! an accepted program ended in the per-user cache, keyed by the binary, the items its run
//! reaches, the check's facts there, the limits and the host it reads, and prints a later run
//! from it: a pass under that key alone, any other end under the program's whole load too.

use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::{self, OutputWithin, Scratch};

/// `weir <args>` in `cwd` with the per-user cache in `cache` and both caches on by name, so
/// under a mutation pass's recording too, `vars` set: (exit code, stdout, stderr). A pass's
/// `WEIR_SCHEMA_MUTANT` is kept.
fn cached(cwd: &Path, cache: &Path, vars: &[(&str, &str)], args: &[&str]) -> (i32, String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_weir"));
    cmd.current_dir(cwd)
        .env("XDG_CACHE_HOME", cache)
        .env("WEIR_CHECK_CACHE", "1")
        .env("WEIR_TEST_CACHE", "1")
        .args(args);
    for (k, v) in vars {
        cmd.env(k, v);
    }
    let out = cmd.output_within(common::RUN_LIMIT).expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// The kept test runs in `cache` (an `XDG_CACHE_HOME`), each path with its bytes: not the
/// summaries of programs' reach digests beside them (`weir-tests`).
fn entries(cache: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let Ok(rd) = std::fs::read_dir(cache.join("weir")) else {
        return Vec::new();
    };
    let mut out: Vec<(PathBuf, Vec<u8>)> = (rd.flatten())
        .map(|e| e.path())
        .filter(|p| (p.file_name()).is_some_and(|n| n.to_string_lossy().starts_with("test-")))
        .map(|p| {
            let bytes = std::fs::read(&p).expect("read entry");
            (p, bytes)
        })
        .filter(|(_, bytes)| bytes.starts_with(b"weir-test\n"))
        .collect();
    out.sort();
    out
}

/// Tests `ta` and `tb` pass through `a` and `b`; `tf` fails at its own line; `te` reads a
/// variable and `tr` a file, through the host's overlay.
const TESTS: &str = "\
use std::fs::{Blocking, cwd};
use std::env::{var};
fn a() -> Int { 1 }
fn b() -> Int { 2 }
fn main() -> Int { a() +% b() }
#[test]
fn ta() { let _ = a(); }
#[test]
fn tb() { let _ = b(); }
#[test]
fn tf() with Panic { if b() == 2 { Panic.panic(\"two\") } }
#[test]
fn te() with Env, Alloc, Panic { if var(b\"WEIR_KEPT_PROBE\").is_some() { Panic.panic(\"set\") } }
#[test]
fn tr() with Sys, Alloc, Panic {
    with Blocking { if let Ok(d) = cwd() { if d.read_all(b\"flag\").is_ok() { Panic.panic(\"flag\") } } }
}
";

/// A run keeps one entry per test that reads no host file, printing what a run with the cache
/// off does, and a second run prints the same from them, writing none; an edit of `b` is a miss
/// for the tests reaching it alone; a line added above every item leaves each pass's key but
/// moves the failure's lines, which a run prints moved; a variable `te` reads and a file `tr`
/// reads change their tests' ends.
#[test]
fn a_kept_test_run_is_keyed_by_its_reach_its_load_and_its_host() {
    let dir = Scratch::new("cli-kept-test");
    let cache = dir.join("cache");
    let prog = dir.join("t.weir");
    std::fs::write(&prog, TESTS).expect("write");
    let test = |vars: &[(&str, &str)]| cached(dir.path(), &cache, vars, &["test", "t.weir"]);
    let first = test(&[]);
    assert_eq!(first.0, 9, "{first:?}");
    for line in ["test ta: ok", "test tb: ok", "test te: ok", "test tr: ok"] {
        assert!(first.1.contains(line), "{line}: {first:?}");
    }
    assert!(first.1.contains("test tf: FAILED\n"), "{first:?}");
    assert!(first.1.contains("halt \"two\" at 11:"), "{first:?}");
    let cold = super::kept_check::uncached(dir.path(), &dir.join("cold"), &["test", "t.weir"]);
    assert_eq!(cold, first, "the cache off");
    let kept = entries(&cache);
    assert_eq!(kept.len(), 4, "ta, tb, tf and te: {kept:?}");
    assert_eq!(test(&[]), first, "read back");
    assert_eq!(entries(&cache), kept, "a hit writes nothing");

    // `te` reads the variable, `tr` the file: their ends follow them.
    let set = test(&[("WEIR_KEPT_PROBE", "1")]);
    assert!(set.1.contains("test te: FAILED"), "{set:?}");
    std::fs::write(dir.join("flag"), "x").expect("write flag");
    let flagged = test(&[]);
    assert!(flagged.1.contains("test tr: FAILED"), "{flagged:?}");
    std::fs::remove_file(dir.join("flag")).expect("remove flag");
    assert_eq!(test(&[]), first);

    // `b` edited: `tb` and `tf` reach it, `ta` and `te` do not.
    std::fs::write(
        &prog,
        TESTS.replace("fn b() -> Int { 2 }", "fn b() -> Int { 1 +% 1 }"),
    )
    .expect("edit");
    let before = entries(&cache);
    assert_eq!(test(&[]), first);
    let after = entries(&cache);
    let added = (after.iter()).filter(|e| !before.contains(e)).count();
    assert_eq!(added, 2, "{after:?}");

    // A comment above every item: no item changes, but the failure's report names lines the
    // load moved, so it runs again and prints them.
    std::fs::write(&prog, format!("// moved\n{TESTS}")).expect("edit");
    let before = entries(&cache);
    let moved = test(&[]);
    assert!(moved.1.contains("halt \"two\" at 12:"), "{moved:?}");
    assert_eq!(
        moved.1.replace(" at 12:", " at 11:"),
        first.1,
        "only the failure's lines moved"
    );
    let after = entries(&cache);
    let changed: Vec<_> = (after.iter()).filter(|e| !before.contains(e)).collect();
    assert_eq!(
        changed.len(),
        1,
        "the failure's entry, rewritten: {changed:?}"
    );
    assert_eq!(after.len(), before.len());
}

/// The cache switched off, a schema build recording the mutants a run reaches with no switch
/// named, `--explore`, and a program with errors whose clean tests still run: none keeps a test
/// run. A recording run that names both switches keeps its runs.
#[test]
fn switched_off_recording_explored_and_rejected_runs_keep_no_test() {
    let empty = |cache: &Path| {
        std::fs::read_dir(cache.join("weir"))
            .into_iter()
            .flatten()
            .flatten()
            .all(|e| !e.file_name().to_string_lossy().starts_with("test-"))
    };
    let dir = Scratch::new("cli-kept-test-off");
    let cache = dir.join("cache");
    std::fs::write(dir.join("t.weir"), TESTS).expect("write");
    let reach = dir.join("reach");
    let reach = reach.to_str().expect("utf-8 path");
    for (vars, args) in [
        (&[("WEIR_TEST_CACHE", "0")][..], &["test", "t.weir"][..]),
        (&[("WEIR_CHECK_CACHE", "0")][..], &["test", "t.weir"][..]),
        (&[][..], &["test", "--explore", "t.weir"][..]),
    ] {
        let (code, out, err) = cached(dir.path(), &cache, vars, args);
        assert_eq!(code, 9, "{vars:?} {args:?}: {out}{err}");
        assert!(empty(&cache), "{vars:?} {args:?}");
    }
    let recording = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .env("XDG_CACHE_HOME", &cache)
        .env_remove("WEIR_CHECK_CACHE")
        .env_remove("WEIR_TEST_CACHE")
        .env("WEIR_SCHEMA_REACH", reach)
        .args(["test", "t.weir"])
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    assert_eq!(recording.status.code(), Some(9), "{recording:?}");
    assert!(empty(&cache), "recording");
    let named = dir.join("named");
    let vars = [("WEIR_SCHEMA_REACH", reach)];
    let (code, out, err) = cached(dir.path(), &named, &vars, &["test", "t.weir"]);
    assert_eq!(code, 9, "{out}{err}");
    assert!(!empty(&named), "recording, both switches named");
    std::fs::write(
        dir.join("t.weir"),
        TESTS.replace("fn b() -> Int { 2 }", "fn b() -> Int { x }"),
    )
    .expect("write");
    let (code, out, _) = cached(dir.path(), &cache, &[], &["test", "t.weir"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("test ta: ok"), "{out}");
    assert!(empty(&cache), "a program with errors");
}
