//! Sleep sets against the unreduced explorer on the examples whose exploration is budget-bound at
//! the default bounds, explored exhaustively at smaller ones (the corpus and surface harnesses run
//! the same differential on every case), explorations from checkpoints against explorations
//! from the start on every program the suites explore, and samples (`--sample`) likewise. Tier
//! `check`. One case per worker (`harness = false` over `common::run_cases`), each named
//! `<check>::<program>`.

mod common;

use std::path::Path;
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, PoisonError};

use weir::Analysis;
use weir::interp::{self, ExploreBudget, Limits, Rare, Steer, StopOn};
use weir::package::FsLoader;
use weir::por::Reduction;

/// The two kvd programs `kvd_sleep_sets_agree` explores.
const KVD: [&str; 2] = ["examples/core/kvd.w", "examples/kvd.weir"];

/// Decision 890: kvd's two workers explore exhaustively at one preemption and no device
/// reordering, and sleep sets reach the unreduced exploration's outcomes on fewer paths.
fn kvd_sleep_sets_agree(f: &str) -> Result<(), String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let limits = (Limits::DEFAULT.with(Rare::Preempt, 1)).with(Rare::Reorder, 0);
    let budget = ExploreBudget::paths(4096);
    let path = root.join(f).display().to_string();
    let src = std::fs::read_to_string(&path).expect("read example");
    let an = Analysis::load(&path, &src, &FsLoader, Default::default());
    let idx = an.accepted().expect("checks");
    let none = interp::explore(&idx, "main", limits, budget, Reduction::None, None);
    match common::reduction_agrees(&idx, limits, budget, &none)? {
        sleep if !none.exhaustive() || sleep.paths >= none.paths => Err(format!(
            "unreduced {} paths (exhaustive: {}), sleep sets {}",
            none.paths,
            none.exhaustive(),
            sleep.paths
        )),
        _ => Ok(()),
    }
}

/// A program the suites explore, and how: checked, or unchecked as a reject case runs, with the
/// `//~ UNCHECKED` category its exploration from the start stops at, when it names a violation.
struct Explored {
    /// Its path from the repository root: its cases' program.
    name: String,
    path: String,
    src: String,
    checked: bool,
    limits: Limits,
    budget: ExploreBudget,
    expect: Option<common::Category>,
}

/// Every program the suites explore: the corpus's accept cases, and its reject cases run
/// unchecked as the corpus harness runs them (`common::judge`), the same of tests/surface/, and
/// the programs of tests/std/ and of the examples (`common::example_files`).
fn explored() -> Vec<Explored> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut out = Vec::new();
    let mut add = |f: &Path, accept: bool, paths: usize, fuel: u64| {
        let src = std::fs::read_to_string(f).expect("read program");
        let (io_faults, weak, unchecked) = match common::annotations(&src, accept) {
            Ok(common::Expect::Accept(run)) => (run.io_faults, run.weak, None),
            Ok(common::Expect::Reject {
                io_faults,
                unchecked,
                ..
            }) => (io_faults, None, unchecked),
            _ => return,
        };
        let limits = match accept {
            true => Limits::DEFAULT,
            false => Limits {
                fuel: 10_000,
                depth: 500,
                ..Limits::DEFAULT
            },
        };
        out.push(Explored {
            name: f.strip_prefix(root).unwrap_or(f).display().to_string(),
            path: f.display().to_string(),
            src,
            checked: accept,
            limits: (limits.with(Rare::IoFaults, io_faults.unwrap_or(0)))
                .with(Rare::Weak, weak.unwrap_or(0)),
            budget: ExploreBudget {
                paths,
                fuel,
                jobs: 1,
                checkpoint_bytes: 0,
                ..ExploreBudget::default()
            },
            expect: unchecked.filter(|c| matches!(c, common::Category::Violation(_))),
        });
    };
    // Each set at the paths its own suite explores: the corpus's and surface harnesses'
    // `MAX_PATHS`, tests/std.rs's 64 (`std_programs_conform`), the examples' 48 (this test's).
    let fuel = ExploreBudget::SMALL.fuel;
    for (dir, ext, accept, paths) in [
        ("tests/corpus/accept", "w", true, common::MAX_PATHS),
        ("tests/corpus/reject", "w", false, common::MAX_PATHS),
        ("tests/surface/accept", "weir", true, common::MAX_PATHS),
        (
            "tests/surface/accept/generic",
            "weir",
            true,
            common::MAX_PATHS,
        ),
        ("tests/surface/reject", "weir", false, common::MAX_PATHS),
        ("tests/std", "weir", true, 64),
    ] {
        for f in common::case_files_ext(root, dir, ext) {
            add(&f, accept, paths, fuel);
        }
    }
    let mut examples = common::example_files("w");
    examples.extend(common::example_files("weir"));
    for f in &examples {
        add(f, true, 48, 2_000_000);
    }
    out
}

/// Explorations in `weir explore`'s room running at once, at most two: one may hold its GiB (a
/// std `net_` program's fewest-deviations search filled it), so one per test worker would not fit
/// a host's memory.
static BIG_ROOMS: (Mutex<usize>, Condvar) = (Mutex::new(0), Condvar::new());

/// `f`, run once fewer than two explorations hold `weir explore`'s room (`BIG_ROOMS`).
fn in_big_room<R>(f: impl FnOnce() -> R) -> R {
    let (held, freed) = &BIG_ROOMS;
    let lock = || held.lock().unwrap_or_else(PoisonError::into_inner);
    let mut n = (freed.wait_while(lock(), |n| *n >= 2)).unwrap_or_else(PoisonError::into_inner);
    *n += 1;
    drop(n);
    let r = f();
    *lock() -= 1;
    freed.notify_one();
    r
}

/// Checkpoints change no path (docs/research/explore-checkpoints.md): every program the suites
/// explore, explored from checkpoints on one thread with a small room, on three threads sharing a
/// tiny one, and, depth first, with `weir explore`'s room, runs the paths it runs from the start,
/// in the same order, each with the same answers, result (a violation a resumed run noted
/// included) and fuel, depth first and fewest deviations first, and reports the same exploration;
/// the exploration from the start stops at the violation a program's `//~ UNCHECKED` names. Each
/// path's record holds its result, so a violation lost or an outcome changed differs at its path.
fn checkpoints_change_no_path(p: &Explored) -> Result<(), String> {
    let an = Analysis::load(&p.path, &p.src, &FsLoader, Default::default());
    let idx = match p.checked {
        true => an.accepted(),
        false => an.unchecked_index().ok(),
    };
    let Some(idx) = idx else { return Ok(()) };
    let path = &p.path;
    let mut fails = Vec::new();
    for stop_on in [StopOn::Violation, StopOn::Failure] {
        let explore = |b| interp::explore_recorded(&idx, "main", p.limits, b, stop_on);
        let budget = p.budget;
        let (ex, runs, _) = explore(budget);
        let stopped = (ex.stopped.as_ref()).map(|s| common::Category::of_stop(&s.reason));
        if stop_on == StopOn::Violation && p.expect.is_some() && stopped != p.expect {
            fails.push(format!(
                "{path}: stopped at {stopped:?}, expected {:?}",
                p.expect
            ));
        }
        // `weir explore`'s room in its default search only: fewest deviations first, a std
        // `net_` program fills the GiB, and four of them at once outgrew a 16 GiB cap.
        let default = ExploreBudget::default().checkpoint_bytes;
        let rooms = [(1 << 20, 1), (64 << 10, 3), (default, 1)];
        let rooms = &rooms[..if stop_on == StopOn::Violation { 3 } else { 2 }];
        for &(bytes, jobs) in rooms {
            let b = ExploreBudget {
                checkpoint_bytes: bytes,
                jobs,
                ..budget
            };
            let (ex2, runs2, counts) = match bytes == default {
                true => in_big_room(|| explore(b)),
                false => explore(b),
            };
            let at = (runs.iter().zip(&runs2)).position(|(a, b)| a != b);
            if at.is_some() || runs.len() != runs2.len() || format!("{ex:?}") != format!("{ex2:?}")
            {
                let ran = |r: Option<&interp::PathRecord>| match r.and_then(|r| r.run.as_ref()) {
                    Some(r) => common::Category::of(r).to_string(),
                    None => "none".into(),
                };
                let (a, b) = at.map_or((None, None), |i| (runs.get(i), runs2.get(i)));
                fails.push(format!(
                        "{path} ({stop_on:?}, {bytes} bytes, {jobs} jobs): {} paths from the start, {} from checkpoints, first differing path {at:?}: {} from the start, {} from checkpoints",
                        runs.len(),
                        runs2.len(),
                        ran(a),
                        ran(b),
                    ));
            }
            // Within the budget, and every place given back; every trail released once
            // every path ran.
            let kept = ex2.exhaustive().then_some(counts.kept);
            if counts.peak_bytes > bytes || counts.live != 0 || kept.is_some_and(|k| k != 0) {
                fails.push(format!("{path} ({stop_on:?}, {jobs} jobs): {counts:?}"));
            }
        }
    }
    match fails.is_empty() {
        true => Ok(()),
        false => Err(fails.join("\n")),
    }
}

/// A sample (`Steer::Sample`, decision 8600) runs the same paths, in the same order, each with
/// the same answers, result and fuel, from the start on one thread and from its default path's
/// checkpoints on one and three, over every program the suites explore (64 paths each); its
/// drawn paths keep no trail, so at most the default path's is left, and some resume from it. A
/// grown sample (`Steer::Grow`, decision 8604), whose generations read the paths before them,
/// likewise, over 136 paths: two generations and part of a third.
fn samples_are_the_same_from_checkpoints_and_at_any_jobs(p: &Explored) -> Result<(), String> {
    let steers = [
        (
            Steer::Sample {
                seed: 1,
                deviations: 3,
            },
            64,
        ),
        (
            Steer::Grow {
                seed: 1,
                deviations: 3,
            },
            136,
        ),
    ];
    let an = Analysis::load(&p.path, &p.src, &FsLoader, Default::default());
    let idx = match p.checked {
        true => an.accepted(),
        false => an.unchecked_index().ok(),
    };
    let Some(idx) = idx else { return Ok(()) };
    let mut resumed = 0;
    for (steer, paths) in steers {
        let budget = ExploreBudget {
            paths: p.budget.paths.min(paths),
            steer,
            ..p.budget
        };
        let explore = |bytes, jobs| {
            let b = ExploreBudget {
                checkpoint_bytes: bytes,
                jobs,
                ..budget
            };
            interp::explore_recorded(&idx, "main", p.limits, b, StopOn::Failure)
        };
        let (ex, runs, _) = explore(0, 1);
        for (bytes, jobs) in [(1 << 20, 1), (64 << 10, 3)] {
            let (ex2, runs2, counts) = explore(bytes, jobs);
            if runs != runs2 || format!("{ex:?}") != format!("{ex2:?}") || counts.kept > 1 {
                return Err(format!(
                    "{} ({steer:?}, {bytes} bytes, {jobs} jobs): {} paths from the start, {} from checkpoints, {counts:?}",
                    p.path,
                    runs.len(),
                    runs2.len()
                ));
            }
            resumed += counts.resumed;
        }
    }
    RESUMED.fetch_add(resumed, Ordering::Relaxed);
    Ok(())
}

/// The drawn paths of the sample cases run that resumed from their default path's checkpoints.
static RESUMED: AtomicUsize = AtomicUsize::new(0);

/// A checkpoint is a `clone` of the interpreter's whole state (`M`, src/interp.rs), derived, so
/// a field added to it is copied; the fields left out are only those of type `Outside`, the
/// run's observers and the classes of its choices a sample's default path records. The
/// checkpoints a run takes are the search's (`Snaps`, src/interp/explore.rs), not the machine's.
/// A state field wrapped in `Outside`, or a hand-written `Clone`, would leave it out of every
/// checkpoint and fail here.
fn a_checkpoint_copies_every_state_field() -> Result<(), String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(root.join("src/interp.rs")).expect("read interp.rs");
    let lines: Vec<&str> = src.lines().collect();
    let at = (lines.iter())
        .position(|l| l.starts_with("struct M<'a, 'p, 't> {"))
        .expect("the machine's struct");
    assert_eq!(lines[at - 1], "#[derive(Clone)]", "M's Clone is derived");
    assert!(
        !src.contains("impl Clone for M") && !src.contains("> Clone for M<"),
        "M's Clone is derived, not written"
    );
    let outside: Vec<&str> = (lines[at + 1..].iter())
        .take_while(|l| **l != "}")
        .filter(|l| l.contains(": Outside<"))
        .filter_map(|l| l.trim().split(':').next())
        .collect();
    assert_eq!(outside, ["classes", "sink", "walk", "sleep"]);
    Ok(())
}

/// One check of one program.
enum Check<'e> {
    Kvd(&'static str),
    Checkpoints(&'e Explored),
    Samples(&'e Explored),
    Copies,
}

struct Case<'e> {
    name: String,
    check: Check<'e>,
}

fn run(c: &Case) -> Result<(), String> {
    match c.check {
        Check::Kvd(f) => kvd_sleep_sets_agree(f),
        Check::Checkpoints(p) => checkpoints_change_no_path(p),
        Check::Samples(p) => samples_are_the_same_from_checkpoints_and_at_any_jobs(p),
        Check::Copies => a_checkpoint_copies_every_state_field(),
    }
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    let explored = explored();
    let mut cases: Vec<Case> = (KVD.iter())
        .map(|&f| Case {
            name: format!("kvd_sleep_sets_agree::{f}"),
            check: Check::Kvd(f),
        })
        .collect();
    // The programs explored at their own suite's budget (tests/std's 64 paths, the examples' 48)
    // first: whole programs, they are most of the binary's CPU, and one started last would run
    // alone at the end.
    let mut order: Vec<&Explored> = explored.iter().collect();
    order.sort_by_key(|p| p.budget.paths == common::MAX_PATHS);
    for p in order {
        cases.push(Case {
            name: format!("checkpoints_change_no_path::{}", p.name),
            check: Check::Checkpoints(p),
        });
        cases.push(Case {
            name: format!(
                "samples_are_the_same_from_checkpoints_and_at_any_jobs::{}",
                p.name
            ),
            check: Check::Samples(p),
        });
    }
    cases.push(Case {
        name: "a_checkpoint_copies_every_state_field".into(),
        check: Check::Copies,
    });
    cases.retain(|c| sel.selects(&c.name));
    if sel.listed(cases.iter().map(|c| c.name.as_str())) {
        return ExitCode::SUCCESS;
    }
    let sampled = (cases.iter())
        .filter(|c| matches!(c.check, Check::Samples(_)))
        .count();
    let unblessed = None::<fn(&Case) -> _>;
    let (pass, mut fail) = common::run_cases(&cases, |c| &c.name, unblessed, run);
    // Over every program only: one program's drawn paths may all run from the start.
    if sampled == explored.len() && fail == 0 && RESUMED.load(Ordering::Relaxed) == 0 {
        println!("FAIL samples: no drawn path resumed from its default path's checkpoints");
        fail += 1;
    }
    println!("\npor: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
