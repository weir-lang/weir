//! `weir explore --sample` and `--grow` find the seeded Raft bugs (decisions 8600, 8604;
//! docs/research/explore-steer.md §4, §6): each bug of examples/raft/bugs.weir that a sample
//! reaches in minutes, within the paths its seed took when measured, its coins replayed by `weir
//! run --coins` to the same halt. Tier `check`: each search runs Raft paths of about half a
//! CPU-second, the two-arm ones about a thousand of them on three threads. One case per worker
//! (`harness = false` over `common::run_cases`): a hunt is `sample_finds_the_seeded_raft_bugs::
//! <steer>/<its arguments>`.

mod common;

use std::path::Path;
use std::process::{Command, ExitCode};
use std::time::Duration;

use common::OutputWithin;

/// A search that finds its bug in the paths it is allowed takes a few minutes of one core.
const LIMIT: Duration = Duration::from_secs(1800);

/// `weir <args>` in the repository root: (exit code, stdout).
fn weir(args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")))
        .args(args)
        .output_within(LIMIT)
        .expect("run weir");
    let stdout = String::from_utf8(out.stdout).expect("utf-8 stdout");
    (out.status.code().expect("exit code"), stdout)
}

/// A seeded bug, the hunt's arguments that exhibit it, the steering (`--sample` or `--grow`), its
/// seed and most deviations, the most paths it may take to find it, the threads it runs on, and
/// the property its halt names.
struct Hunt {
    args: &'static str,
    steer: &'static str,
    seed: &'static str,
    deviations: &'static str,
    paths: usize,
    jobs: &'static str,
    halt: &'static str,
}

const HUNTS: &[Hunt] = &[
    Hunt {
        args: "dedup 1 4 0 0 0 1 1 2",
        steer: "--sample",
        seed: "1",
        deviations: "3",
        paths: 19,
        jobs: "1",
        halt: "Linearizability",
    },
    Hunt {
        args: "conflict 1 4 0 0 0 68",
        steer: "--sample",
        seed: "1",
        deviations: "3",
        paths: 70,
        jobs: "1",
        halt: "Log Matching",
    },
    Hunt {
        args: "snapshot 1 4 0 0 0 1 4 4",
        steer: "--sample",
        seed: "1",
        deviations: "3",
        paths: 18,
        jobs: "1",
        halt: "State Machine Safety",
    },
    Hunt {
        args: "dedup 1 4 0 0 0 1 1 2",
        steer: "--grow",
        seed: "1",
        deviations: "3",
        paths: 2,
        jobs: "1",
        halt: "Linearizability",
    },
    Hunt {
        args: "conflict 1 4 0 0 0 68",
        steer: "--grow",
        seed: "1",
        deviations: "3",
        paths: 20,
        jobs: "1",
        halt: "Log Matching",
    },
    Hunt {
        args: "snapshot 1 4 0 0 0 1 4 4",
        steer: "--grow",
        seed: "1",
        deviations: "3",
        paths: 3,
        jobs: "1",
        halt: "State Machine Safety",
    },
    Hunt {
        args: "ack 2 4 1 30",
        steer: "--grow",
        seed: "1",
        deviations: "2",
        paths: 1133,
        jobs: "3",
        halt: "Leader Completeness",
    },
    Hunt {
        args: "vote 2 4 1 0 0 4 4 3",
        steer: "--grow",
        seed: "1",
        deviations: "2",
        paths: 914,
        jobs: "3",
        halt: "Election Safety",
    },
];

/// Each hunt finds its bug within its paths (exit 9), and `weir run --coins` replays the path it
/// prints to the same halt.
fn sample_finds_the_seeded_raft_bugs(h: &Hunt) -> Result<(), String> {
    let max = h.paths.to_string();
    let mut args = vec![
        "explore",
        "--stop-on-failure",
        "--jobs",
        h.jobs,
        "--max-fuel",
        "50000000",
        "--total-fuel",
        "100000000000000",
        "--max-paths",
        &max,
        h.steer,
        h.seed,
        "--deviations",
        h.deviations,
        "examples/raft/hunt.weir",
        "--",
    ];
    args.extend(h.args.split(' '));
    let (code, out) = weir(&args);
    let Some(coins) = out.lines().find_map(|l| l.strip_prefix("coin: ")) else {
        return Err(format!("exit {code}, no failure found\n{out}"));
    };
    let halt = format!("outcome: halt \"{}", h.halt);
    if code != 9 || !out.contains(&halt) {
        return Err(format!("exit {code}, not `{halt}`\n{out}"));
    }
    let mut replay = vec!["run", "--max-fuel", "50000000", "--coins", coins];
    replay.push("examples/raft/hunt.weir");
    replay.push("--");
    replay.extend(h.args.split(' '));
    let (code, run) = weir(&replay);
    match code == 9 && run.contains(&halt) {
        true => Ok(()),
        false => Err(format!("`--coins {coins}` replayed to exit {code}\n{run}")),
    }
}

/// `weir run --explain-path` names a world's `fault` that cut a link as the cut, not as the op
/// another task completed next (AckBeforeSync's `136,138`: the cut that keeps the entry from
/// one follower, then the other's failed sync).
fn explain_path_names_a_cut() -> Result<(), String> {
    let args = [
        "run",
        "--max-fuel",
        "50000000",
        "--explain-path",
        "--coins",
        "136,138",
        "examples/raft/hunt.weir",
        "--",
        "ack",
        "2",
        "4",
        "1",
        "30",
    ];
    let (code, out) = weir(&args);
    assert_eq!(code, 9, "{out}");
    let cut = "  #136 fault: the link was cut: the op stalls, its process cut off from the other nodes' until the cut heals\n";
    assert!(out.contains(cut), "{out}");
    assert!(out.contains("  #138 fault: sync failed (EIO) at "), "{out}");
    Ok(())
}

/// A hunt, or the `--explain-path` replay.
enum Case {
    Hunt(String, &'static Hunt),
    Explain,
}

impl Case {
    fn name(&self) -> &str {
        match self {
            Case::Hunt(name, _) => name,
            Case::Explain => "explain_path_names_a_cut",
        }
    }
}

fn main() -> ExitCode {
    let sel = common::Selection::from_args();
    let mut hunts: Vec<&'static Hunt> = HUNTS.iter().collect();
    // Longest first, by the paths a hunt may take: the two thousand-path hunts are most of the
    // binary's CPU, and one started behind the others would run alone at the end.
    hunts.sort_by_key(|h| std::cmp::Reverse(h.paths));
    let mut cases: Vec<Case> = (hunts.into_iter())
        .map(|h| {
            let steer = h.steer.trim_start_matches('-');
            let args = h.args.replace(' ', "-");
            Case::Hunt(
                format!("sample_finds_the_seeded_raft_bugs::{steer}/{args}"),
                h,
            )
        })
        .chain([Case::Explain])
        .collect();
    cases.retain(|c| sel.selects(c.name()));
    if sel.listed(cases.iter().map(Case::name)) {
        return ExitCode::SUCCESS;
    }
    let unblessed = None::<fn(&Case) -> _>;
    let (pass, fail) = common::run_cases(&cases, Case::name, unblessed, |c| match c {
        Case::Hunt(_, h) => sample_finds_the_seeded_raft_bugs(h),
        Case::Explain => explain_path_names_a_cut(),
    });
    println!("\nsteer: {pass} passed, {fail} failed");
    match fail {
        0 => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
