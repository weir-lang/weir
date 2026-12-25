//! What selfhost/ holds, by the Rust `weir`: each of its programs, and each module none of them
//! reaches, checks with no error and no warning, its `.iface` files current; and its `#[test]`s pass,
//! built natively.
//!
//! As the other suites of selfhost/, in no landing that leaves selfhost/ as it is: a load of a whole program of it takes
//! a minute.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::collections::BTreeSet;
use std::path::Path;
use std::process::{Command, Output};

use common::par_map;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn weir(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(args)
        .output()
        .expect("run weir")
}

/// Each `.weir` file of selfhost/ with its text.
fn modules() -> Vec<(String, String)> {
    fn under(dir: &Path, out: &mut Vec<(String, String)>) {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let p = e.expect("an entry").path();
            if p.is_dir() {
                under(&p, out);
            } else if p.extension().is_some_and(|x| x == "weir") {
                let name = p.strip_prefix(root()).expect("in the repository");
                let name = name.to_str().expect("a UTF-8 path").to_string();
                out.push((name, std::fs::read_to_string(&p).expect("read a module")));
            }
        }
    }
    let mut out = Vec::new();
    under(&root().join("selfhost"), &mut out);
    out.sort();
    out
}

/// The module paths `src`'s `use` lines name, a path of an item with its module's.
fn used(src: &str) -> impl Iterator<Item = &str> {
    (src.lines())
        .filter_map(|l| l.strip_prefix("use ").or(l.strip_prefix("pub use ")))
        .flat_map(|l| {
            let path = l.split(['{', ';', ' ']).next().unwrap_or("");
            let path = path.trim_end_matches("::");
            [path, path.rsplit_once("::").map_or(path, |(of, _)| of)]
        })
}

fn no_faults(what: &str, bad: Vec<String>) {
    for b in &bad {
        eprintln!("DRIFT {b}");
    }
    assert!(bad.is_empty(), "{} {what}", bad.len());
}

#[test]
fn every_program_checks_clean() {
    let all = modules();
    let named: BTreeSet<&str> = all.iter().flat_map(|(_, src)| used(src)).collect();
    let loads: Vec<&str> = (all.iter())
        .filter_map(|(file, src)| {
            let main = src.lines().any(|l| l.starts_with("fn main("));
            let path = file.strip_prefix("selfhost/")?.strip_suffix(".weir")?;
            let path = path.replace('/', "::");
            (main || !named.contains(path.as_str())).then_some(file.as_str())
        })
        .collect();
    assert!(10 < loads.len(), "{loads:?}");
    let bad = par_map(&loads, |&file| {
        let mut out = weir(&["check", "--format", "short", file]);
        if String::from_utf8_lossy(&out.stderr).contains(": no `main` function") {
            out = weir(&["check", "--lib", "--format", "short", file]);
        }
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        let first = (said.iter().flat_map(|s| s.lines()))
            .find(|l| l.contains(": warning[") || !out.status.success());
        first.map(|l| format!("{file}: {l}"))
    });
    no_faults(
        "programs are not clean",
        bad.into_iter().flatten().collect(),
    );
}

/// The program of all the tests. A module with tests that it does not name is one of the runtime's
/// (`selfhost/rt/`): it calls symbols that runtime alone has, which the self-hosted `weir` links into
/// every program and the Rust one does not.
const TESTS: &str = "selfhost/tests.weir";

/// `--filter`s for the tests of `all` a run judges (`selfhost::sample`), none for each: a test is a
/// build of its own, and all of `TESTS` take four CPU hours.
fn sample(all: &[(String, String)]) -> Vec<String> {
    let (first, step) = selfhost::sample();
    if step == 1 {
        return Vec::new();
    }
    (all.iter().filter(|(f, _)| !f.starts_with("selfhost/rt/")))
        .flat_map(|(_, src)| src.split("\n#[test]\n").skip(1))
        .filter_map(|after| after.split_once("fn ")?.1.split(['(', '[']).next())
        .skip(first)
        .step_by(step)
        .flat_map(|name| ["--filter".to_string(), format!("::{name}")])
        .collect()
}

/// Tests of the runtime the self-hosted `weir` does not run yet: it says R-Interface of a module they
/// load whose `.iface` is current by the Rust one (a region read that has no name). It only shrinks.
const NOT_RUN: [&str; 2] = ["selfhost/rt/paths_test.weir", "selfhost/rt/uring_test.weir"];

#[test]
fn every_test_passes() {
    let all = modules();
    let (_, program) = all.iter().find(|(f, _)| f == TESTS).expect(TESTS);
    let named: BTreeSet<&str> = used(program).collect();
    let ours = selfhost::ASM.program("weir");
    let mut runs = vec![(TESTS, Path::new(env!("CARGO_BIN_EXE_weir")))];
    for (file, src) in &all {
        let path = file
            .trim_start_matches("selfhost/")
            .trim_end_matches(".weir");
        let path = path.replace('/', "::");
        if src.lines().any(|l| l == "#[test]") && !named.contains(path.as_str()) {
            assert!(path.starts_with("rt::"), "{TESTS} does not name {path}");
            runs.push((file, &ours));
        }
    }
    let sample = sample(&all);
    let bad = par_map(&runs, |(file, weir)| {
        let out = Command::new(weir)
            .current_dir(root())
            .args(["test", "--native", file])
            .args(sample.iter().filter(|_| *file == TESTS))
            .output()
            .expect("run a weir");
        let not_run = NOT_RUN.contains(file);
        if out.status.success() {
            return not_run.then(|| format!("{file}: it passes: take it out of `NOT_RUN`"));
        }
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        let said = said.concat();
        let first = (said.lines()).find(|l| !l.is_empty() && !l.ends_with(": ok"));
        if not_run && said.contains("R-Interface") {
            return None;
        }
        Some(format!("{file}: {}", first.unwrap_or("no word")))
    });
    no_faults(
        "programs have a test that fails",
        bad.into_iter().flatten().collect(),
    );
}
