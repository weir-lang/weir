//! The self-hosted checker (`selfhost/check/`, docs/research/selfhost-check.md §3) against the
//! corpus, whose cases name the exact (rule, line) pairs `weir check` reports.
//!
//! It is an oracle for `weir check` and gates nothing (docs/design.md, design decision 20): a pair
//! only one of them reports is a defect of one, or of docs/core.md. No landing runs this suite, as
//! none runs tests/selfhost.rs.

mod common;
#[path = "selfhost_check/mutants.rs"]
mod mutants;
#[path = "common/selfhost.rs"]
mod selfhost;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Mutex, PoisonError};

use common::{Scratch, blessing, par_map};
use weir::Analysis;

/// What it and `weir check` say apart and nobody has a reason for: a line `missed <case> <rule>
/// <line>`, `extra <case> <rule> <line>`, or `accepted <program> <rule>` for a pair it reports of an
/// accepted one. It only shrinks: one that no longer holds fails too. `WEIR_BLESS=1` rewrites it.
const KNOWN: &str = "tests/selfhost_check/known";

/// Pairs it reports that `weir check` does not, each with why. `weir check` reports some faults
/// once, or stops at another rule.
const EXTRA: [(&str, &str, u32, &str); 2] = [
    (
        "R-loop-closure-warm-loan-ill-typed",
        "R-Escape",
        21,
        "told at the store that outlives the block, not at the block's end, line 26",
    ),
    (
        "R-par-cap-not-threads-shared",
        "R-Par",
        13,
        "the tree has no line for a `par`'s capability: told at the `par`, not at line 14",
    ),
];

/// Fails when `got`, what the two say apart, is not `KNOWN`'s lines of `kinds`, or rewrites those.
fn as_known(kinds: &[&str], got: BTreeSet<String>) {
    static LIST: Mutex<()> = Mutex::new(());
    let _list = LIST.lock().unwrap_or_else(PoisonError::into_inner);
    let text = std::fs::read_to_string(root().join(KNOWN)).expect("read the list");
    let ours = |l: &&str| kinds.iter().any(|k| l.split(' ').next() == Some(k));
    let known: BTreeSet<String> = text.lines().filter(ours).map(String::from).collect();
    if blessing() {
        let (head, rest): (Vec<&str>, Vec<&str>) = text.lines().partition(|l| l.starts_with('#'));
        let kept = rest.into_iter().filter(|l| !ours(l)).map(String::from);
        let lines: BTreeSet<String> = kept.chain(got).collect();
        let text: String = (head.into_iter().map(String::from).chain(lines))
            .map(|l| l + "\n")
            .collect();
        std::fs::write(root().join(KNOWN), text).expect("write the list");
        return;
    }
    for l in got.difference(&known) {
        eprintln!("DRIFT {l}: not in {KNOWN}");
    }
    for l in known.difference(&got) {
        eprintln!("DRIFT {l}: no more so: take it out of {KNOWN}");
    }
    assert!(got == known, "not what {KNOWN} says");
}

/// What it says of the mutants of a quarter of the accept cases (`mutants::mutant`). A case that is
/// added moves the counts one time in four, by its own mutant.
const MUTANTS: Tally = Tally {
    accepted: 86,
    refused: 462,
    unread: 95,
    same: 511,
    extra: 3,
    on_accepted: 0,
};

#[derive(Debug, Default, PartialEq)]
struct Tally {
    /// Those `weir check` accepts, those it refuses, and those neither parses.
    accepted: usize,
    refused: usize,
    unread: usize,
    /// Those of which both report the same pairs. It only rises.
    same: usize,
    /// Pairs it reports of a refused one that `weir check` does not: most follow a fault
    /// both report.
    extra: usize,
    /// Accepted ones it reports a pair of: a defect of one of the two, or of docs/core.md.
    on_accepted: usize,
}

type Pairs = BTreeSet<(String, u32)>;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn run(cmd: &mut Command) -> Output {
    cmd.current_dir(root()).output().expect("run")
}

fn weir() -> Command {
    Command::new(env!("CARGO_BIN_EXE_weir"))
}

/// `file` as the checker, run in the root, may open it: a path below its working directory.
fn in_root(file: &Path) -> &Path {
    file.strip_prefix(root()).expect("a file of the tree")
}

/// The `rule line` pairs `lines` are.
fn pairs<'a>(lines: impl Iterator<Item = &'a str>) -> Pairs {
    lines
        .map(|l| {
            let (rule, line) = l.split_once(' ').expect("a rule and a line");
            (rule.to_string(), line.parse().expect("a line number"))
        })
        .collect()
}

/// What the checker at `exe` reports of each of `files`, more than one, under `dir`: `None` for
/// one that does not parse.
fn reported_all(exe: &Path, dir: &Path, files: &[PathBuf]) -> Vec<Option<Pairs>> {
    let out = (Command::new(exe).args(files).current_dir(dir).output()).expect("run the checker");
    let text = String::from_utf8_lossy(&out.stdout);
    let said: Vec<Option<Pairs>> = (text.split("= ").skip(1))
        .map(|of| {
            let mut lines = of.lines();
            let head = lines.next().expect("a file and its exit");
            (!head.ends_with(" 3")).then(|| pairs(lines))
        })
        .collect();
    assert!(
        out.status.success() && said.len() == files.len(),
        "after {} of {files:?}: {}: {}",
        said.len(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    said
}

/// What the checker at `exe` reports of the `.w` file `file`, under the working directory.
fn reported(exe: &Path, dir: &Path, file: &Path) -> Result<Pairs, String> {
    let out = (Command::new(exe).arg(file).current_dir(dir).output()).expect("run the checker");
    let said = String::from_utf8_lossy(&out.stderr);
    // 3 is a file it did not read or parse.
    if !matches!(out.status.code(), Some(0..=2)) {
        return Err(format!("{}: {}: {said}", file.display(), out.status));
    }
    Ok(pairs(String::from_utf8_lossy(&out.stdout).lines()))
}

/// Nothing is reported of a program `weir check` accepts but what `KNOWN` says: the corpus's accept cases, and what `weir
/// elaborate` prints of every surface one.
#[test]
fn reports_nothing_of_an_accepted_program() {
    let dir = Scratch::new("selfhost-check-accept");
    let exe = selfhost::ASM.program("check");
    let cases = common::case_files_ext(root(), "tests/corpus/accept", "w");
    let mut programs = common::surface_example_files();
    for d in ["tests/surface/accept", "tests/std"] {
        programs.extend(common::case_files_ext(root(), d, "weir"));
    }
    // The other programs of selfhost/ hold these, or are ten times their size.
    for p in ["fmt", "compile", "check"] {
        programs.push(root().join(format!("selfhost/{p}.weir")));
    }
    let numbered: Vec<(usize, PathBuf)> = programs.into_iter().enumerate().collect();
    let elaborated = par_map(&numbered, |(i, p)| {
        let out = run(weir().arg("elaborate").arg(p));
        if !out.status.success() {
            return None;
        }
        let name = PathBuf::from(format!("{i}.w"));
        std::fs::write(dir.join(&name), out.stdout).expect("write a program");
        Some((name, p.clone()))
    });
    let elaborated: Vec<(PathBuf, PathBuf)> = elaborated.into_iter().flatten().collect();
    assert!(1500 < elaborated.len(), "{} elaborated", elaborated.len());
    let told = |p: &Path, got: Pairs| -> Vec<String> {
        let name = in_root(p).display();
        (got.iter())
            .map(|(r, _)| format!("accepted {name} {r}"))
            .collect()
    };
    let mut wrong = par_map(&cases, |c| {
        reported(&exe, root(), in_root(c)).map(|got| told(c, got))
    });
    wrong.extend(par_map(&elaborated, |(w, p)| {
        match reported(&exe, dir.path(), w).map_err(|halt| format!("{}: {halt}", p.display()))? {
            got if got.is_empty() => Ok(Vec::new()),
            // Not accepted as Core W: an example of a refusal, or a module, which has no `main`.
            _ if !run(weir().arg("check").arg(dir.join(w))).status.success() => Ok(Vec::new()),
            got => Ok(told(p, got)),
        }
    }));
    let wrong: Result<Vec<Vec<String>>, String> = wrong.into_iter().collect();
    let wrong = wrong.unwrap_or_else(|halt| panic!("{halt}"));
    as_known(&["accepted"], wrong.into_iter().flatten().collect());
}

/// FNV-1a, so a case's mutant is its name's alone.
fn hash(name: &str) -> u64 {
    name.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// Off the corpus: of small mutants of the accept cases it reports what `weir check` does, but for
/// the counts of `MUTANTS`.
#[test]
fn reports_what_weir_check_does_of_mutants() {
    let dir = Scratch::new("selfhost-check-mutants");
    let exe = selfhost::ASM.program("check");
    let cases = common::case_files_ext(root(), "tests/corpus/accept", "w");
    let mutants: Vec<(String, String)> = (cases.iter())
        .filter_map(|c| {
            let name = c.file_stem().expect("a name").to_string_lossy();
            let seed = hash(&name);
            if !(seed >> 32).is_multiple_of(4) {
                return None;
            }
            let src = std::fs::read_to_string(c).expect("read a case");
            // It reads what a `use` names from `std/` where it runs, and there is none there.
            if src.lines().any(|l| l.starts_with("use ")) {
                return None;
            }
            let (edits, text) = mutants::mutant(&src, seed)?;
            Some((format!("{name}, {edits}"), text))
        })
        .collect();
    let files: Vec<PathBuf> = (0..mutants.len())
        .map(|i| PathBuf::from(format!("{i}.w")))
        .collect();
    for (f, (_, text)) in files.iter().zip(&mutants) {
        std::fs::write(dir.join(f), text).expect("write a mutant");
    }
    let theirs = par_map(&mutants, |(_, text)| {
        let an = Analysis::new("mutant.w", text);
        let report = an.report().ok()?;
        let sm = an.sources();
        Some(
            (report.diags.iter())
                .map(|d| (d.rule.to_string(), sm.loc(d.span).line))
                .collect::<Pairs>(),
        )
    });
    let runs: Vec<&[PathBuf]> = files.chunks(files.len().div_ceil(16)).collect();
    let ours = par_map(&runs, |fs| reported_all(&exe, dir.path(), fs)).concat();
    let mut got = Tally::default();
    for (((of, text), theirs), ours) in mutants.iter().zip(&theirs).zip(&ours) {
        let (theirs, ours) = match (theirs, ours) {
            (Some(t), Some(o)) => (t, o),
            (None, None) => {
                got.unread += 1;
                continue;
            }
            _ => panic!("only one of the two parses a mutant of {of}:\n{text}"),
        };
        got.same += usize::from(theirs == ours);
        if theirs.is_empty() {
            got.accepted += 1;
            if !ours.is_empty() {
                got.on_accepted += 1;
                println!("accepted, a mutant of {of}: {ours:?}\n{text}");
            }
        } else {
            got.refused += 1;
            for p in ours.difference(theirs) {
                got.extra += 1;
                println!("extra, a mutant of {of}: {p:?}, not of {theirs:?}");
            }
        }
    }
    assert_eq!(got, MUTANTS, "pin the new counts");
}

/// On each reject case it reports the case's pairs but what `KNOWN` says is missed, and no pair
/// the case does not name but those of `EXTRA` and `KNOWN`.
#[test]
fn reports_the_pairs_of_the_reject_cases() {
    let exe = selfhost::ASM.program("check");
    let cases = common::case_files_ext(root(), "tests/corpus/reject", "w");
    let judged = par_map(&cases, |c| {
        let src = std::fs::read_to_string(c).expect("read a case");
        let named: Pairs = (common::error_anns(&src))
            .map(|a| (a.rule.to_string(), a.line))
            .collect();
        let got = reported(&exe, root(), in_root(c));
        if !src.contains("\n//~ PARSE @") {
            return (named, got);
        }
        // A case the parser rejects has no pairs, and is not read.
        let read = |_| Err(format!("{}: parsed", c.display()));
        (named, got.map_or_else(|_| Ok(Pairs::new()), read))
    });
    let (mut apart, mut met) = (BTreeSet::new(), BTreeSet::new());
    for (c, (named, got)) in cases.iter().zip(&judged) {
        let name = c.file_stem().expect("a name").to_string_lossy();
        let got = got.as_ref().unwrap_or_else(|halt| panic!("{halt}"));
        for (r, l) in named.difference(got) {
            apart.insert(format!("missed {name} {r} {l}"));
        }
        for (r, l) in got.difference(named) {
            match EXTRA
                .iter()
                .position(|e| e.0 == name && e.1 == r && e.2 == *l)
            {
                Some(i) => _ = met.insert(i),
                None => _ = apart.insert(format!("extra {name} {r} {l}")),
            }
        }
    }
    for (_, (f, r, l, _)) in EXTRA.iter().enumerate().filter(|(i, _)| !met.contains(i)) {
        eprintln!("DRIFT extra {f} {r} {l}: no more so: take it out of `EXTRA`");
    }
    as_known(&["missed", "extra"], apart);
    assert_eq!(met.len(), EXTRA.len(), "an entry of `EXTRA` is not met");
}
