//! What selfhost/ holds, by the Rust `weir`: each of its programs, and each module none of them
//! reaches, checks with no error and no warning, its `.iface` files current; and its `#[test]`s pass,
//! built natively.
//!
//! As the other suites of selfhost/, in no landing that leaves selfhost/ as it is: a load of a whole program of it takes
//! a minute.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::collections::{BTreeMap, BTreeSet};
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

/// The path a `use` names the module of `file` by.
fn module(file: &str) -> String {
    file.trim_start_matches("selfhost/")
        .trim_end_matches(".weir")
        .replace('/', "::")
}

fn no_faults(what: &str, bad: Vec<String>) {
    for b in &bad {
        eprintln!("DRIFT {b}");
    }
    assert!(bad.is_empty(), "{} {what}", bad.len());
}

/// The commit a landing lands on, where this is one: `just land` alone sets `WEIR_LANDING`, and GitHub's
/// gate, which names its base in `WEIR_NATIVE_SINCE` too, is to do what a landing leaves out.
fn landing() -> Option<String> {
    std::env::var_os("WEIR_LANDING")?;
    let since = std::env::var("WEIR_NATIVE_SINCE").ok();
    since.filter(|_| selfhost::sample().1 != 1)
}

/// Of `loads`, those a landing checks: a load is five minutes of a cpu, and nearly all of it is the
/// checker's modules, which a dozen programs share. What may fail by the merge is a module it
/// changes, or whose `.iface` it does, and one that names such a module; where it changes the Rust
/// `weir` or std, what the largest program reads, which is nearly every module, and every
/// twentieth program, in turn (`selfhost::sample`). Each of those is in a load that is kept. All of
/// them where no landing says what it changes, as on GitHub and in `just background`.
fn owed<'a>(loads: &[&'a str], all: &[(String, String)]) -> Vec<&'a str> {
    let Some(since) = landing() else {
        return loads.to_vec();
    };
    let out = Command::new("git")
        .current_dir(root())
        .args(["diff", "--name-only", &since])
        .output()
        .expect("run git");
    assert!(out.status.success(), "{out:?}");
    let changed = String::from_utf8_lossy(&out.stdout);
    picked(loads, all, &changed, selfhost::sample())
}

fn picked<'a>(
    loads: &[&'a str],
    all: &[(String, String)],
    changed: &str,
    (first, step): (usize, usize),
) -> Vec<&'a str> {
    let uses: BTreeMap<String, BTreeSet<&str>> = (all.iter())
        .map(|(f, src)| (module(f), used(src).collect()))
        .collect();
    let moved: BTreeSet<String> = (changed.lines())
        .filter(|f| f.starts_with("selfhost/"))
        .filter_map(|f| f.strip_suffix(".weir").or(f.strip_suffix(".iface")))
        .map(module)
        .collect();
    let every = (changed.lines()).any(|f| f.starts_with("src/") || f.starts_with("std/"));
    // What each load reads, itself first.
    let mut held: Vec<(&'a str, BTreeSet<&str>)> = (loads.iter())
        .map(|&f| {
            let (mut seen, mut todo) = (BTreeSet::new(), vec![module(f)]);
            while let Some(m) = todo.pop() {
                let Some((m, names)) = uses.get_key_value(&m) else {
                    continue;
                };
                if seen.insert(m.as_str()) {
                    todo.extend(names.iter().map(|n| n.to_string()));
                }
            }
            (f, seen)
        })
        .collect();
    let largest = held.iter().max_by_key(|(_, h)| h.len()).expect("a program");
    let turn = held.iter().skip(first).step_by(step);
    let mut owed: BTreeSet<&str> = (uses.iter())
        .filter(|(m, names)| moved.contains(*m) || names.iter().any(|n| moved.contains(*n)))
        .map(|(m, _)| m.as_str())
        .collect();
    if every {
        let itself = turn.filter_map(|(f, _)| Some(uses.get_key_value(&module(f))?.0.as_str()));
        owed.extend(largest.1.iter().copied().chain(itself));
    }
    let mut kept = Vec::new();
    while !owed.is_empty() {
        let most = held.iter().map(|(_, h)| h.intersection(&owed).count());
        let (at, n) = (most.enumerate().max_by_key(|&(_, n)| n)).expect("a program");
        assert!(n > 0, "no program reads {owed:?}");
        let (f, read) = held.swap_remove(at);
        owed.retain(|m| !read.contains(m));
        kept.push(f);
    }
    kept
}

/// A landing that changes a module checks a program that reads it and each file that names it; one
/// that changes the Rust `weir` the largest program and the one whose turn it is; one that changes
/// neither, nothing.
#[test]
fn a_landing_checks_what_it_may_break() {
    let all = [
        ("a", "use m::{x};\nfn main() {}"),
        ("b", "use m::{x};\nuse n::{y};\nfn main() {}"),
        ("c", "use n::{y};\nfn main() {}"),
        ("m", "use deep::{z};"),
        ("n", ""),
        ("deep", ""),
    ]
    .map(|(m, src)| (format!("selfhost/{m}.weir"), src.to_string()));
    let loads = ["selfhost/a.weir", "selfhost/b.weir", "selfhost/c.weir"];
    let kept = |changed: &str| {
        let mut kept = picked(&loads, &all, changed, (2, 20));
        kept.sort_unstable();
        kept.concat().replace("selfhost/", "").replace(".weir", "")
    };
    assert_eq!(kept("selfhost/deep.weir\ndocs/x.md"), "b");
    assert_eq!(kept("selfhost/m.iface"), "ab");
    assert_eq!(kept("selfhost/c.weir"), "c");
    assert_eq!(kept("src/lib.rs"), "bc");
    assert_eq!(kept("docs/x.md"), "");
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
    let loads = owed(&loads, &all);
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

/// Where the tests are that the self-hosted `weir` builds: one that runs the checker and the monitor
/// under handlers of its own has the Rust one's native lowering make an instance of every function
/// for each set of them, past any memory (`a_rule_left_out_is_missed`).
const WIDE: &str = "selfhost/fuzz/";

/// The tests of `TESTS` a run judges (`selfhost::sample`), as `--filter`s, a run of `weir test` for
/// each group, and whether the self-hosted `weir` is to build it (`WIDE`): a test is a build of its
/// own, one after another in a run (four CPU hours for all), and a load of the program is half a
/// build, so three in a run. One run of a landing's thirteen was 46 minutes, the shortest a landing
/// could be.
fn samples(all: &[(String, String)], named: &BTreeSet<&str>) -> Vec<(bool, Vec<String>)> {
    let (first, step) = selfhost::sample();
    let names: Vec<(bool, &str)> = (all
        .iter()
        .filter(|(f, _)| named.contains(module(f).as_str())))
    .flat_map(|(f, src)| {
        let tests = src.split("\n#[test]\n").skip(1);
        tests.map(|after| (f.starts_with(WIDE), after))
    })
    .filter_map(|(wide, after)| Some((wide, after.split_once("fn ")?.1.split(['(', '[']).next()?)))
    .skip(if step == 1 { 0 } else { first })
    .step_by(step)
    .collect();
    assert!(!names.is_empty(), "no test of {TESTS} to judge");
    let (wide, others): (Vec<_>, Vec<_>) = names.iter().partition(|(wide, _)| *wide);
    let size = names.len().div_ceil(16).max(3);
    (wide.chunks(size).chain(others.chunks(size)))
        .map(|group| {
            let filters = (group.iter())
                .flat_map(|(_, name)| ["--filter".to_string(), format!("::{name}")])
                .collect();
            (group[0].0, filters)
        })
        .collect()
}

/// A landing's are built by the self-hosted `weir` alone: the Rust one takes seventeen minutes of a
/// cpu over three tests, most of it to check and lower the whole program once more for each run,
/// and the other two minutes and a half, then twenty seconds for each that finds the first one's
/// check kept. GitHub's gate and `just background` build them by the Rust one.
#[test]
fn every_test_passes() {
    let all = modules();
    let (_, program) = all.iter().find(|(f, _)| f == TESTS).expect(TESTS);
    let named: BTreeSet<&str> = used(program).collect();
    let ours = selfhost::ASM.program("weir");
    let rust = Path::new(env!("CARGO_BIN_EXE_weir"));
    let mut runs: Vec<(&str, &Path, Vec<String>)> = (samples(&all, &named).into_iter())
        .map(|(wide, filters)| {
            let weir = if wide || landing().is_some() {
                &*ours
            } else {
                rust
            };
            (TESTS, weir, filters)
        })
        .collect();
    for (file, src) in &all {
        let path = module(file);
        if src.lines().any(|l| l == "#[test]") && !named.contains(path.as_str()) {
            assert!(path.starts_with("rt::"), "{TESTS} does not name {path}");
            runs.push((file, &ours, Vec::new()));
        }
    }
    let run = |(file, weir, filters): &(&str, &Path, Vec<String>)| {
        let out = Command::new(weir)
            .current_dir(root())
            .args(["test", "--native", file])
            .args(filters)
            .output()
            .expect("run a weir");
        if out.status.success() {
            return None;
        }
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        let said = said.concat();
        let first = (said.lines()).find(|l| !l.is_empty() && !l.ends_with(": ok"));
        Some(format!("{file}: {}", first.unwrap_or("no word")))
    };
    // The first by itself: the others find its check kept.
    let (alone, rest) = runs.split_at(usize::from(landing().is_some()));
    let bad = [par_map(alone, run), par_map(rest, run)].concat();
    no_faults(
        "programs have a test that fails",
        bad.into_iter().flatten().collect(),
    );
}
