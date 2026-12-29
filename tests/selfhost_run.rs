//! The self-hosted interpreter (`selfhost/interp/`, `selfhost/run.weir`) against the Rust one, over
//! the corpus: `run explore --unchecked` prints of each case what `weir explore --unchecked` does,
//! every path's outcomes or the violation that stops them, and `run --unchecked` what `weir run
//! --unchecked` does, trace included. `selfhost/run.known` lists the cases they are known to differ
//! on, and a listed one that agrees fails the whole run; `WEIR_BLESS=1`
//! rewrites it.
//!
//! As the other suites of selfhost/, in no landing that leaves selfhost/ as it is: `just background` runs it. It judges
//! every twentieth case unless `WEIR_SELFHOST_STEP` says otherwise, as `just background` does.

mod common;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::{OutputWithin, blessing, par_map};

/// How long one run may take, on a loaded host too: the longest takes a second alone.
const LIMIT: Duration = Duration::from_secs(60);

const KNOWN: &str = "selfhost/run.known";
const HEAD: &str = "\
# Corpus cases that selfhost/run.weir and `weir run --unchecked` or `weir explore --unchecked` say
# something else of (tests/selfhost_run.rs).
";

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The value of the header line `//~ <key> <value>` of a case.
fn header<'a>(src: &'a str, key: &str) -> &'a str {
    src.lines()
        .find_map(|l| l.strip_prefix("//~ ")?.strip_prefix(key)?.strip_prefix(' '))
        .unwrap_or("0")
}

/// What `exe` prints and exits with for `args`.
fn ran(exe: &Path, args: &[&str], device: &str) -> Result<(String, Option<i32>), String> {
    let out = Command::new(exe)
        .current_dir(root())
        .env("WEIR_DEVICE", device)
        .args(args)
        .output_within(LIMIT)
        .map_err(|_| format!("no end in {LIMIT:?}"))?;
    let said = match out.stdout.is_empty() {
        true => String::from_utf8_lossy(&out.stderr),
        false => String::from_utf8_lossy(&out.stdout),
    };
    Ok((said.lines().map(placeless).collect(), out.status.code()))
}

/// A line a run ends on, without where: the self-hosted interpreter names the form around the
/// operand the Rust one names, so its column is another.
fn placeless(line: &str) -> String {
    let at = line.rsplit_once(" at ").filter(|(_, at)| {
        (at.split_once(':')).is_some_and(|(l, c)| [l, c].iter().all(|n| n.parse::<u32>().is_ok()))
    });
    format!("{}\n", at.map_or(line, |(said, _)| said))
}

/// How the two differ on the case `name`, by the first line that does.
fn differs(run: &Path, name: &str) -> Option<String> {
    let src = std::fs::read_to_string(root().join(name)).expect("read a case");
    if src.contains("\n//~ PARSE @") {
        return None;
    }
    // As tests/common judges a case: a rejected one may loop.
    let fuel: &[&str] = match name.contains("/reject/") {
        true => &["--max-fuel", "10000"],
        false => &[],
    };
    let (faults, weak) = (header(&src, "IO-FAULTS"), header(&src, "WEAK"));
    let every = ["--max-paths", "1024", "--io-faults", faults, "--weak", weak];
    let explore = [&["--unchecked"], &every[..], fuel, &[name]].concat();
    let once = [&["--unchecked"], fuel, &[name]].concat();
    // Both on the simulated device: ours, a program that reads the case from its own, by a flag.
    for (ours, theirs, args) in [
        (&["explore", "--sim"][..], "explore", &explore),
        (&["--sim"], "run", &once),
    ] {
        let ours = ran(run, &[ours, args].concat(), "epoll");
        let weir = Path::new(env!("CARGO_BIN_EXE_weir"));
        let theirs = ran(weir, &[&[theirs][..], args].concat(), "sim");
        if ours == theirs {
            continue;
        }
        let (Ok((ours, a)), Ok((theirs, b))) = (&ours, &theirs) else {
            return Some(format!("{name}: {ours:?}, `weir` {theirs:?}"));
        };
        let line = (ours.lines().zip(theirs.lines())).find(|(x, y)| x != y);
        let (x, y) = line.unwrap_or(("the shorter or the same", ""));
        return Some(format!("{name}: exit {a:?}, {x:?}; `weir`: {b:?}, {y:?}"));
    }
    None
}

/// The compiler, built by itself, and the programs the suites of selfhost/ run, each made once under
/// one lock.
#[test]
#[ignore = "`just land` runs it beside the blessing, so that no suite waits for a build"]
fn makes_what_the_suites_run() {
    for name in ["weir", "weirc", "check", "run", "wasm", "compile"] {
        selfhost::ASM.program(name);
    }
}

#[test]
fn runs_the_cases_as_weir_does() {
    let exe = selfhost::ASM.program("run");
    let (first, step) = selfhost::sample();
    let mut cases: Vec<PathBuf> = common::case_files(root(), "tests/corpus/accept");
    cases.extend(common::case_files(root(), "tests/corpus/reject"));
    let names: Vec<&str> = (cases.iter())
        .map(|c| c.strip_prefix(root()).expect("in the repository"))
        .map(|c| c.to_str().expect("a UTF-8 path"))
        .collect();
    let judged: Vec<&str> = names.iter().copied().skip(first).step_by(step).collect();
    let said = par_map(&judged, |c| differs(&exe, c));
    let list = std::fs::read_to_string(root().join(KNOWN)).unwrap_or_default();
    let known: BTreeSet<&str> = list.lines().filter(|l| !l.starts_with('#')).collect();
    if blessing() {
        // What was not judged stays, while it is a case.
        let kept = (known.iter()).filter(|k| names.contains(k) && !judged.contains(k));
        let differ = (judged.iter().zip(&said)).filter_map(|(c, d)| d.as_ref().map(|_| c));
        let all: BTreeSet<&str> = kept.chain(differ).copied().collect();
        let text: String = all.iter().map(|c| format!("{c}\n")).collect();
        std::fs::write(root().join(KNOWN), HEAD.to_string() + &text).expect("write the list");
        return;
    }
    let mut bad: Vec<String> = (known.iter())
        .filter(|k| !names.contains(k))
        .map(|k| format!("{k}: no case, but in {KNOWN}"))
        .collect();
    for (c, d) in judged.iter().zip(said) {
        match (known.contains(c), d) {
            (false, Some(d)) => bad.push(d),
            (true, None) => {
                let stale = format!("{c}: they agree: take it out of {KNOWN}");
                // A sample only notes it: the whole run holds the list to what is.
                match step {
                    1 => bad.push(stale),
                    _ => eprintln!("note: {stale}"),
                }
            }
            _ => {}
        }
    }
    for b in &bad {
        eprintln!("DRIFT {b}");
    }
    assert!(bad.is_empty(), "{} of {} cases", bad.len(), judged.len());
}
