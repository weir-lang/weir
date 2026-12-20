//! Fused steps against the plain machine (round r12172, `interp::Steps`): every program the
//! suites explore (the corpus's accept cases and its reject cases run unchecked, tests/surface/,
//! tests/std/ and the examples) is run and explored with leaf operands
//! evaluated in the turn of the frame that asked for them (`Steps::Fused`, what a run with no
//! observer takes), and on the plain machine, a turn a step (`Steps::Plain`, what a traced,
//! walked or reduced run takes). Its default path's result (trace and stdout included) and
//! answers must be the same, at its suite's limits and at each fuel from 1 to `FUELS` and each
//! depth from 1 to `DEPTHS`, where a fused run would first run out; and so must each explored
//! path's record (forced answers, answers made, result, fuel) and the exploration, the fused one
//! resuming from checkpoints: enumerated depth first on `JOBS` threads and level by level on
//! one, and sampled (`SAMPLE`) on `JOBS`, under each stop where the two can differ.
//!
//! Arguments, libtest's protocol (`common::Selection`): `cargo test --test steps -- <pat>…` runs
//! the programs whose path contains a pattern; `--list` lists them.

mod common;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use weir::Analysis;
use weir::interp::{self, ExploreBudget, Forced, Limits, Rare, Steer, Step, Steps, StopOn};
use weir::package::FsLoader;

/// The fuels and depths a default path also runs at, from 1: where a fused turn's leaves would
/// first need more fuel than is left, or frames past the bound.
const FUELS: u64 = 48;
const DEPTHS: u32 = 3;

/// The worker threads a fused exploration also runs on, and the steering it is also sampled
/// with (`weir explore --jobs 3`, `--sample 7`).
const JOBS: usize = 3;
const SAMPLE: Steer = Steer::Sample {
    seed: 7,
    deviations: Steer::DEVIATIONS,
};

/// A program the suites explore, and how: checked or unchecked, at its suite's limits and paths.
struct Program {
    path: PathBuf,
    checked: bool,
    limits: Limits,
    paths: usize,
}

/// Every program `checkpoints_change_no_path` (tests/por.rs) explores, at its suite's limits,
/// with at most 64 paths: the steps of a path, not the number of paths, are what fusion changes.
fn programs(root: &Path) -> Vec<Program> {
    let mut out = Vec::new();
    let mut add = |f: PathBuf, accept: bool, paths: usize| {
        let src = std::fs::read_to_string(&f).expect("read program");
        let (io_faults, weak) = match common::annotations(&src, accept) {
            Ok(common::Expect::Accept(run)) => (run.io_faults, run.weak),
            Ok(common::Expect::Reject { io_faults, .. }) => (io_faults, None),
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
        out.push(Program {
            path: f,
            checked: accept,
            limits: (limits.with(Rare::IoFaults, io_faults.unwrap_or(0)))
                .with(Rare::Weak, weak.unwrap_or(0)),
            paths,
        });
    };
    for (dir, ext, accept) in [
        ("tests/corpus/accept", "w", true),
        ("tests/corpus/reject", "w", false),
        ("tests/surface/accept", "weir", true),
        ("tests/surface/accept/generic", "weir", true),
        ("tests/surface/reject", "weir", false),
        ("tests/std", "weir", true),
    ] {
        for f in common::case_files_ext(root, dir, ext) {
            add(f, accept, 64);
        }
    }
    let mut examples = common::example_files("w");
    examples.extend(common::example_files("weir"));
    for f in examples {
        add(f, true, 48);
    }
    out
}

/// The first difference between the fused and the plain machine on `p`, if any.
fn run(p: &Program) -> Result<(), String> {
    let shown = p.path.display().to_string();
    let src = std::fs::read_to_string(&p.path).map_err(|e| e.to_string())?;
    let an = Analysis::load(&shown, &src, &FsLoader, Default::default());
    let idx = match p.checked {
        true => an.accepted(),
        false => an.unchecked_index().ok(),
    };
    // A program that does not check or parse has no run to compare.
    let Some(idx) = idx else { return Ok(()) };
    let mut limits = vec![p.limits];
    limits.extend((1..=FUELS).map(|fuel| Limits { fuel, ..p.limits }));
    limits.extend((1..=DEPTHS).map(|depth| Limits { depth, ..p.limits }));
    for l in limits {
        let fused = interp::run_path(&idx, "main", l, Forced::Made(&[]), None);
        let mut observe = |_: &Step<'_>| {};
        let plain = interp::run_path(&idx, "main", l, Forced::Made(&[]), Some(&mut observe));
        if fused != plain {
            return Err(format!(
                "fuel {}, depth {}: fused {fused:?}\nplain {plain:?}",
                l.fuel, l.depth
            ));
        }
    }
    let explore = |stop_on, steer, steps, jobs, checkpoint_bytes| {
        let budget = ExploreBudget {
            paths: p.paths,
            steps,
            jobs,
            checkpoint_bytes,
            steer,
            ..ExploreBudget::SMALL
        };
        interp::explore_recorded(&idx, "main", p.limits, budget, stop_on)
    };
    // The fused exploration against the plain one, on `jobs` threads; whether the plain one
    // met a path its stop ends on (`StopOn`): a violation, an ill-formed run, or (`Failure`)
    // an outcome that is no value.
    let compare = |stop_on, steer, jobs| {
        let (ex, runs, _) = explore(stop_on, steer, Steps::Plain, 1, 0);
        let (fused_ex, fused_runs, _) = explore(stop_on, steer, Steps::Fused, jobs, 1 << 20);
        let at = format!("{stop_on:?}, {steer:?}, {jobs} jobs");
        if let Some(i) =
            (0..runs.len().max(fused_runs.len())).find(|&i| runs.get(i) != fused_runs.get(i))
        {
            return Err(format!(
                "{at}: path {i}: fused {:?}\nplain {:?}",
                fused_runs.get(i),
                runs.get(i)
            ));
        }
        if format!("{ex:?}") != format!("{fused_ex:?}") {
            return Err(format!("{at}: fused {fused_ex:?}\nplain {ex:?}"));
        }
        let ends = |r: &interp::PathRecord| match &r.run {
            Some(interp::RunResult::Outcome { outcome, .. }) => {
                !matches!(outcome, interp::Outcome::Value(_))
            }
            Some(interp::RunResult::Inconclusive { .. }) => false,
            _ => true,
        };
        Ok(runs.iter().any(ends))
    };
    // Enumerated depth first (`Violation`) on `JOBS` threads and level by level (`Failure`) on
    // one: two orders of the paths, each resuming from other checkpoints.
    compare(StopOn::Violation, Steer::Enumerate, JOBS)?;
    compare(StopOn::Failure, Steer::Enumerate, 1)?;
    // A sample draws the same paths under either stop until one ends it: under `Violation`
    // only when the one under `Failure` met such a path.
    if compare(StopOn::Failure, SAMPLE, JOBS)? {
        compare(StopOn::Violation, SAMPLE, JOBS)?;
    }
    Ok(())
}

fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let sel = common::Selection::from_args();
    let mut cases = programs(root);
    let name = |p: &Program| {
        p.path
            .strip_prefix(root)
            .unwrap_or(&p.path)
            .display()
            .to_string()
    };
    let names: Vec<String> = cases.iter().map(name).collect();
    if sel.listed(names.iter().map(String::as_str)) {
        return ExitCode::SUCCESS;
    }
    let mut named: Vec<(String, Program)> = names.into_iter().zip(cases.drain(..)).collect();
    named.retain(|(n, _)| sel.selects(n));
    if named.is_empty() && !sel.narrowed() {
        println!("FAIL no programs");
        return ExitCode::FAILURE;
    }
    let unblessed = None::<fn(&(String, Program)) -> _>;
    let (pass, fail) = common::run_cases(&named, |(n, _)| n, unblessed, |(_, p)| run(p));
    println!("\nsteps: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
