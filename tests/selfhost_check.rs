//! The self-hosted checker (`selfhost/check/`, docs/research/selfhost-check.md §3) against the
//! corpus, whose cases name the exact (rule, line) pairs `weir check` reports. It judges some of the
//! rules (`RULES`), so it is held to each case's pairs of those.
//!
//! It is an oracle for `weir check` and gates nothing (docs/design.md, design decision 20): a pair
//! only one of them reports is a defect of one, or of docs/core.md. No landing runs this suite, as
//! none runs tests/selfhost.rs.

mod common;
#[path = "selfhost_check/mutants.rs"]
mod mutants;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use common::{Scratch, par_map};
use weir::Analysis;

/// The rules it judges.
const RULES: [&str; 69] = [
    "R-OverflowFact",
    "R-EntryFact",
    "R-EnsureFact",
    "R-Edge",
    "W-GuardMoved",
    "R-Dyn",
    "R-Bound",
    "W-Name",
    "W-Arity",
    "W-TypeArity",
    "W-Root",
    "W-Cap",
    "W-Match",
    "W-For",
    "W-Exit",
    "W-Type",
    "R-Kinds",
    "R-Conform",
    "R-IntLit",
    "R-TypeBound",
    "R-Convert",
    "R-Char",
    "R-Home",
    "R-Canon",
    "W-Const",
    "R-Comptime",
    "R-UnusedCap",
    "R-NoAmbient",
    "R-Interface",
    "R-Array",
    "R-Bytes",
    "W-Cont",
    "W-Align",
    "W-Abort",
    "R-Residual",
    "R-GroundCharge",
    "R-NoMove",
    "W-Move",
    "W-ExplicitDrop",
    "R-Linear",
    "R-Init",
    "R-ContCapture",
    "R-Held",
    "R-Invariant",
    "R-NoReentry",
    "W-Link",
    "R-Canonical",
    "W-Hole",
    "W-FnValue",
    "R-HandOut",
    "R-OnAbort",
    "R-UnsafeScope",
    "R-UnsafeOpaque",
    "R-AtomicOrd",
    "R-Path",
    "R-PanicSite",
    "R-GenCheck",
    "R-RegionRef",
    "R-Device",
    "R-Sys",
    "R-Par",
    "R-FrameAlloc",
    "R-Forget",
    "W-FieldLoop",
    "R-Reflect",
    "R-Escape",
    "R-Loan",
    "R-Store",
    "R-DropRow",
];

/// How many of the reject cases' pairs of `RULES` it reports. It only rises.
const PAIRS: usize = 3141;

/// Pairs it reports that `weir check` does not, each with why. `weir check` reports some faults
/// once, or stops at another rule.
const EXTRA: [(&str, &str, u32, &str); 16] = [
    (
        "R-escape-out-param-sites",
        "R-Store",
        13,
        "a local's borrow left behind an `&mut` parameter, which outlives the unit (R-Store clause \
         6): `weir check` says R-Escape, by the inner block's end",
    ),
    (
        "R-escape-out-param-sites",
        "R-Store",
        25,
        "two stores leave a local's borrow at one exit: `weir check` tells the first, line 23",
    ),
    (
        "R-frozen-state-fresh-reborrow-of-stale-borrow",
        "R-Loan",
        23,
        "`w` and `p` borrow one place: told at the read through `p`, not at the write through `w` \
         before it, line 22",
    ),
    (
        "R-loop-closure-warm-loan-ill-typed",
        "R-Escape",
        21,
        "told at the store that outlives the block, not at the block's end, line 26",
    ),
    (
        "R-owner-destroy-in-new",
        "R-Escape",
        9,
        "the box is in a region that has ended: `weir check` tells the owner's use alone, R-Owner, \
         which is not judged",
    ),
    (
        "R-slice-replace-field",
        "W-Name",
        4,
        "a slice has no field `x`, which docs/core.md calls W-Name: `weir check` says W-Type",
    ),
    (
        "R-conform-tail-suspend",
        "R-Bound",
        9,
        "the capability supplied suspends, which the handler's clause may not: `weir check` stops \
         at the clause, line 8",
    ),
    (
        "R-onabort-raise-clause-bound",
        "R-OnAbort",
        9,
        "told at the `finally` that throws, not where its capability is supplied, line 11",
    ),
    (
        "R-par-cap-not-threads-shared",
        "R-Par",
        13,
        "the tree has no line for a `par`'s capability: told at the `par`, not at line 14",
    ),
    ("R-walk-memo-expansive-settles", "R-Linear", 8, UNREAD),
    ("R-expansive-seen-key-cut", "R-Linear", 9, UNREAD),
    (
        "R-break-join-disagree",
        "R-Linear",
        14,
        "two `break`s disagree: told at the second, not at the `if` that holds both, line 10",
    ),
    (
        "R-model-new-inactive-region-cap",
        "W-ExplicitDrop",
        7,
        "the box is owed whatever serves its region: `weir check` stops at the capability",
    ),
    (
        "R-unwind-guard-break-path-dropped",
        "W-Move",
        17,
        "a `break` in a guard is refused, and ends no path here",
    ),
    (
        "R-terminal-dyn-glue-call-diverges",
        "R-Conform",
        14,
        "told at the `destroy` that runs the glue, not where the arena is made, line 9",
    ),
    (
        "R-span-cap-field",
        "W-Name",
        19,
        "the tree has no line for a capability argument: told at its call, not at line 20",
    ),
];

const UNREAD: &str = "a linear value held an instance deeper: in a program with an expansive \
                      type, which it refuses, `weir check` reads each declaration once";

/// Accept cases, a surface one's line elaborated, it reports a pair of, each with why: docs/core.md
/// refuses what `weir check` takes.
const DIFFERS: [(&str, &str, u32, &str); 2] = [
    (
        "A-region-write-op-raw-and-handle",
        "W-Type",
        8,
        "a handler's region parameter nothing fixes is the ambient region (R-Home clauses 8 and \
         14): `weir check` leaves the handler's own name for it, which is the caller's region's \
         here",
    ),
    (
        "A-surface-loan-repoint-cursor-field",
        "R-Loan",
        21,
        "a write through an `&mut` re-pointed in one arm alone ends the loans of where it still \
         points on the other's path (R-Loan clause 15): `weir check` keeps them",
    ),
];

/// Takes what `DIFFERS` says is reported of `file` out of `got`.
fn take_differing(file: &Path, got: &mut Pairs) {
    let name = file.file_stem().expect("a name").to_string_lossy();
    for (_, r, l, _) in DIFFERS.iter().filter(|d| d.0 == name) {
        assert!(
            got.remove(&(r.to_string(), *l)),
            "`DIFFERS`: {name} is not reported"
        );
    }
}

/// What it says of the mutants of a quarter of the accept cases (`mutants::mutant`). A case that is
/// added moves the counts one time in four, by its own mutant.
/// The one it reports of an accepted mutant is right: `leak_ref` of a pool is R-RegionRef in
/// docs/core.md (R-GenCheck clause 2), and `weir check` takes it.
const MUTANTS: Tally = Tally {
    accepted: 80,
    refused: 437,
    unread: 87,
    same: 472,
    extra: 2,
    on_accepted: 1,
};

#[derive(Debug, Default, PartialEq)]
struct Tally {
    /// Those `weir check` accepts, those it refuses, and those neither parses.
    accepted: usize,
    refused: usize,
    unread: usize,
    /// Those of which both report the same pairs of `RULES`. It only rises.
    same: usize,
    /// Pairs of `RULES` it reports of a refused one that `weir check` does not: most follow a fault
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

/// The checker, built in `dir`.
fn checker(dir: &Scratch) -> PathBuf {
    let exe = dir.join("check");
    let args = ["build", "-O", "selfhost/check.weir", "-o"];
    let built = run(weir().args(args).arg(&exe));
    assert!(built.status.success(), "check: {built:?}");
    exe
}

/// Nothing is reported of a program `weir check` accepts: the corpus's accept cases, and what `weir
/// elaborate` prints of every surface one.
#[test]
fn reports_nothing_of_an_accepted_program() {
    let dir = Scratch::new("selfhost-check-accept");
    let exe = checker(&dir);
    let cases = common::case_files_ext(root(), "tests/corpus/accept", "w");
    let mut programs = common::surface_example_files();
    for d in ["tests/surface/accept", "tests/std", "selfhost"] {
        programs.extend(common::case_files_ext(root(), d, "weir"));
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
    let mut wrong: Vec<String> = par_map(&cases, |c| match reported(&exe, root(), in_root(c)) {
        Ok(mut got) => {
            take_differing(c, &mut got);
            (got.iter())
                .map(|(r, l)| format!("{}:{l}: {r}", c.display()))
                .collect()
        }
        Err(halt) => vec![halt],
    })
    .concat();
    wrong.extend(
        par_map(&elaborated, |(w, p)| match reported(&exe, dir.path(), w) {
            Ok(got) if got.is_empty() => Vec::new(),
            // Not accepted as Core W: an example of a refusal, or a module, which has no `main`.
            Ok(_) if !run(weir().arg("check").arg(dir.join(w))).status.success() => Vec::new(),
            Ok(mut got) => {
                take_differing(p, &mut got);
                (got.iter())
                    .map(|(r, l)| format!("{} elaborated, line {l}: {r}", p.display()))
                    .collect()
            }
            Err(halt) => vec![format!("{} elaborated: {halt}", p.display())],
        })
        .concat(),
    );
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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
    let exe = checker(&dir);
    let cases = common::case_files_ext(root(), "tests/corpus/accept", "w");
    let mutants: Vec<(String, String)> = (cases.iter())
        .filter_map(|c| {
            let name = c.file_stem().expect("a name").to_string_lossy();
            let seed = hash(&name);
            if !(seed >> 32).is_multiple_of(4) {
                return None;
            }
            let src = std::fs::read_to_string(c).expect("read a case");
            // It refuses a program with a `use` whole.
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
        let judged = |(r, _): &&(String, u32)| RULES.contains(&r.as_str());
        let known: Pairs = theirs.iter().filter(judged).cloned().collect();
        got.same += usize::from(known == *ours);
        if theirs.is_empty() {
            got.accepted += 1;
            if !ours.is_empty() {
                got.on_accepted += 1;
                println!("accepted, a mutant of {of}: {ours:?}\n{text}");
            }
        } else {
            got.refused += 1;
            for p in ours.difference(&known) {
                got.extra += 1;
                println!("extra, a mutant of {of}: {p:?}, not of {theirs:?}");
            }
        }
    }
    assert_eq!(got, MUTANTS, "pin the new counts");
}

/// On each reject case it reports the case's pairs of `RULES`, `PAIRS` of them in all, and no pair
/// the case does not name but those of `EXTRA`.
#[test]
fn reports_the_pairs_of_the_reject_cases() {
    let dir = Scratch::new("selfhost-check-reject");
    let exe = checker(&dir);
    let cases = common::case_files_ext(root(), "tests/corpus/reject", "w");
    let judged = par_map(&cases, |c| {
        let src = std::fs::read_to_string(c).expect("read a case");
        let named: Pairs = (common::error_anns(&src))
            .map(|a| (a.rule.to_string(), a.line))
            .filter(|(r, _)| RULES.contains(&r.as_str()))
            .collect();
        let got = reported(&exe, root(), in_root(c));
        if !src.contains("\n//~ PARSE @") {
            return (named, got);
        }
        // A case the parser rejects has no pairs, and is not read.
        let read = |_| Err(format!("{}: parsed", c.display()));
        (named, got.map_or_else(|_| Ok(Pairs::new()), read))
    });
    let allowed: BTreeMap<(&str, &str, u32), &str> = EXTRA
        .iter()
        .map(|&(f, r, l, why)| ((f, r, l), why))
        .collect();
    let (mut found, mut wrong, mut met) = (0, Vec::new(), BTreeSet::new());
    let mut missed: BTreeMap<String, usize> = BTreeMap::new();
    for (c, (named, got)) in cases.iter().zip(&judged) {
        let name = c.file_stem().expect("a name").to_string_lossy();
        let got = match got {
            Ok(got) => got,
            Err(halt) => {
                wrong.push(halt.clone());
                continue;
            }
        };
        found += named.intersection(got).count();
        for (r, _) in named.difference(got) {
            *missed.entry(r.clone()).or_default() += 1;
        }
        for (r, l) in got.difference(named) {
            let key = (&*name, r.as_str(), *l);
            if allowed.contains_key(&key) {
                met.insert(EXTRA.iter().position(|e| (e.0, e.1, e.2) == key));
            } else {
                wrong.push(format!(
                    "{}:{l}: {r}, which the case does not name",
                    c.display()
                ));
            }
        }
    }
    println!("missed by rule: {missed:?}");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert_eq!(met.len(), EXTRA.len(), "an entry of `EXTRA` is not met");
    assert_eq!(
        found, PAIRS,
        "pairs of the reject cases reported: pin the new count"
    );
}
