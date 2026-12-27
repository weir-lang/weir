//! Builds a tree's test targets in the `gate` profile and reads cargo's JSON messages: the test
//! executables, or the compiler errors and where they are.

use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde_json::Value;

use crate::exec;
use crate::list::Mutant;

/// A test target the pass builds and runs: `lib` is the library's unit tests (the unit test of
/// `no_fixpoint`, which no program reaches, decision 136, and the laws).
pub struct Target {
    pub name: &'static str,
    /// A directory prefix: the target joins only a pass with a mutant there (`native`: the
    /// native lowering's suite joins a pass over `src/native/` alone, decision 9100).
    pub only_for: Option<&'static str>,
    /// Tests the pass neither records nor runs, as `suite::SKIP`'s sweeps: exact names, or, one
    /// that ends in `/`, every test below that directory.
    pub skip: &'static [&'static str],
    pub cases: Cases,
}

/// Which of a target's tests a pass records and a mutant may run. Every test still runs in
/// `just check` and `just land`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cases {
    /// Every test.
    Every,
    /// Of its tests sorted by name, `of` spread evenly over the list (as tests/std_base.rs's
    /// `WEIR_STD_BASE_N` picks), the only ones recorded and selected; of those reaching a mutant,
    /// past those tried first (its line's and function's killers, the pass's, the branch's), it
    /// runs the `run` cheapest by unmutated CPU. A mutant missed so is missed on a sample.
    Sample { of: NonZeroUsize, run: NonZeroUsize },
}

impl Cases {
    /// Of `names`, those recorded: all, or the sample, sorted.
    pub fn candidates(self, mut names: Vec<String>) -> Vec<String> {
        let Cases::Sample { of, .. } = self else {
            return names;
        };
        names.sort_unstable();
        let (n, all) = (of.get(), names.len());
        let mut k = 0;
        names.retain(|_| {
            k += 1;
            (k - 1) * n % all < n
        });
        names
    }

    /// How many of a mutant's selected tests run past those tried first, when bounded.
    pub fn run(self) -> Option<NonZeroUsize> {
        match self {
            Cases::Every => None,
            Cases::Sample { run, .. } => Some(run),
        }
    }
}

const fn every(name: &'static str) -> Target {
    Target {
        name,
        only_for: None,
        skip: &[],
        cases: Cases::Every,
    }
}

const fn sample(of: usize, run: usize) -> Cases {
    match (NonZeroUsize::new(of), NonZeroUsize::new(run)) {
        (Some(of), Some(run)) if run.get() <= of.get() => Cases::Sample { of, run },
        _ => panic!("a sample of none, or running more than it holds"),
    }
}

pub const TARGETS: &[Target] = &[
    every("lib"),
    every("corpus"),
    every("spec"),
    every("examples"),
    every("cli"),
    // A test a case file (tests/cases.rs), so the text of diagnostics, the packages' commands and
    // each command's answer have their killers. The 594 under cli/ took 208 CPU-s of a recording's
    // 3,477 at f2ef26418; the others build native programs and run them for minutes.
    Target {
        skip: &["tests/cases/native/", "tests/cases/std/"],
        ..every("cases")
    },
    every("incremental"),
    every("surface"),
    // 3,113 loads that nearly every surface-lowering function reaches: a survivor there ran
    // them all, 70 minutes (backlog L41 item 53), and recording them cost 1,914 CPU-s traced.
    // Of 150 src/surface/lower mutants, the samples of 50, 100, 200 and 400 killed 30, 30, 33
    // and 36, and 800 three more of the 400's 83 survivors (decision 12368); a mutant runs every
    // candidate reaching it, its 20 cheapest of the 400 having killed 31 of 36.
    Target {
        cases: sample(800, 800),
        ..every("std_base")
    },
    // The whole-std demand property (decision 11040), out of the library's tests: without it a
    // mutant of demand-driven lowering loses its killer. Of 75 mutants of its demand.rs, the
    // samples of 50, 100, 200 and 400 killed 24, 26, 27 and 29, its 20 cheapest 16 of 29; 800
    // was not measured (decision 12368).
    Target {
        cases: sample(400, 400),
        ..every("std_demand")
    },
    every("lsp"),
    every("fmt"),
    every("copies"),
    // Each machine-applicable fix and `owned` suggestion over the reject corpora, applied and
    // checked again: what only a diagnostic's help carries (backlog L64 item 11).
    every("fixes"),
    Target {
        name: "native",
        only_for: Some("src/native/"),
        skip: NATIVE_SLOW,
        cases: Cases::Every,
    },
];

/// tests/native.rs's tests over 5 s on 8 threads at c964ffb4f: the corpus, std, example and
/// generated differentials, the x86-level sweeps, the threaded and real-backend runs. The whole
/// binary took 3,238 CPU-s; the other 195 tests alone took 75 and killed 19 of 20 mutants of
/// `src/native/` drawn from round r8900's lines that the whole binary killed, the 20th once
/// `const_byte_view_differential` joined them (decisions 9100, 9101).
/// A native lowering line the rest leave unpinned gets a fast test, as a checker line gets a
/// corpus case; `cargo test --test native` still runs these. `checked_programs_lower` lowers the
/// self-hosted toolchain: past 24 GB in one process, where ten run at once.
const NATIVE_SLOW: &[&str] = &[
    "base64::base64_programs_at_each_x86_level",
    "contract::checked_programs_lower",
    "corpus_accept_differential",
    "device_operand_edges_real_backends",
    "durable_demo_resumes_natively_and_replays_the_explored_failure",
    "examples_differential",
    "floats::float_display_matches_interpreter",
    "generated_programs_differential",
    "held_completions_cross_takes_and_threads",
    "http_closed_world_matches_interpreter",
    "http_evented_serves_curl_real_backends",
    "http_mains_differential",
    "lockfree_map_on_threads",
    "notify_all_reaches_free_threads_real_backends",
    "par_threadable_verdicts",
    "par_threaded_membership",
    "par_threaded_tsan",
    "pauses_replay_only_in_the_interpreter",
    "release_glue_that_suspends_runs_from_the_releasing_frame",
    "scan::scan_programs_at_each_x86_level",
    "shield_at_child_start_differential",
    "shield_at_child_start_in_release_glue_differential",
    "shield_between_with_and_suspension_differential",
    "sim_demo_runs_natively_and_replays_the_explored_failure",
    "sim_storage_examples_differential",
    "simd::borrow_alignment_claims_hold",
    "simdisk_demo_runs_natively_and_replays_the_explored_failure",
    "simulated_disk_faults_replay_natively",
    "spawn_child_started_in_code_under_its_handler",
    "std_net_programs_real_backends",
    "std_pool_programs_threaded",
    "std_programs_differential",
    "std_tests_native_agree",
    "stdin_real_backends",
    "stdout_is_written_before_a_wait_real_backends",
    "utf8::utf8_programs_at_each_x86_level",
    "wc_example_real_backends",
];

fn target(name: &str) -> Option<&'static Target> {
    TARGETS.iter().find(|t| t.name == name)
}

/// Whether the pass leaves out test `test` of target `name` (`Target::skip`).
pub fn skips(name: &str, test: &str) -> bool {
    let skip = target(name).map_or(&[][..], |t| t.skip);
    skip.iter()
        .any(|s| test == *s || s.ends_with('/') && test.starts_with(s))
}

/// Which of target `name`'s tests a pass records and runs.
pub fn cases(name: &str) -> Cases {
    target(name).map_or(Cases::Every, |t| t.cases)
}

/// The targets a pass over `mutants` builds and runs, in `TARGETS`' order.
pub fn targets(mutants: &[Mutant]) -> Vec<&'static str> {
    (TARGETS.iter())
        .filter(|t| {
            t.only_for
                .is_none_or(|p| mutants.iter().any(|m| m.file.starts_with(p)))
        })
        .map(|t| t.name)
        .collect()
}

/// How a tree is built.
#[derive(Clone, Copy)]
pub enum Profile {
    /// The schema build, once per pass: `gate`, optimized with debug assertions and overflow
    /// checks. Not incremental: an incremental optimized build has miscompiled the checker
    /// (decision 3859).
    Gate,
    /// A mutant built alone: the `test` profile, incremental, so each rebuild after a one-line
    /// edit costs ~11 CPU-s where `gate` costs ~620 (decision 4571); the same assertions and
    /// overflow checks, its tests about five times slower (`slowdown`).
    Debug,
}

impl Profile {
    /// CPU time of a test here over its time in the `Gate` build, measured over `TARGETS`:
    /// 5,350 CPU-s against 1,062 (decision 6101).
    pub fn slowdown(self) -> f64 {
        match self {
            Profile::Gate => 1.0,
            Profile::Debug => 5.0,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Profile::Gate => "gate",
            Profile::Debug => "debug",
        }
    }

    /// Bytes a target directory of every test target takes in this profile, with room to spare.
    pub fn footprint(self) -> u64 {
        match self {
            Profile::Gate => 2 << 30,
            Profile::Debug => 8 << 30,
        }
    }
}

/// The target of `TARGETS` named `name`, as the `'static` name a build takes.
pub fn named(name: &str) -> Option<&'static str> {
    target(name).map(|t| t.name)
}

pub struct Built {
    /// The targets built (`targets`), and per target its test executable.
    pub targets: Vec<&'static str>,
    pub exes: Vec<PathBuf>,
}

/// A compiler error at a place in the tree.
pub struct CompileError {
    pub code: Option<String>,
    /// The first line of rustc's rendering.
    pub message: String,
    pub rendered: String,
    /// Primary spans in the tree: (path from the tree's root, line).
    pub at: Vec<(String, usize)>,
}

pub enum Outcome {
    Built(Built),
    Errors(Vec<CompileError>),
}

/// `cargo test --no-run` of `targets` in `tree` into `target_dir`; `log` gets cargo's output.
/// Returns the CPU seconds it took beside the outcome.
pub fn build(
    tree: &Path,
    target_dir: &Path,
    profile: Profile,
    targets: &[&'static str],
    log: &Path,
) -> Result<(Outcome, f64), String> {
    let mut cmd = Command::new("cargo");
    cmd.current_dir(tree)
        .args(["test", "--no-run", "--message-format=json"])
        .env("CARGO_TARGET_DIR", target_dir)
        // The `kache` wrapper has served stale artifacts.
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_TERM_COLOR", "never");
    match profile {
        Profile::Gate => cmd
            .args(["--profile", "gate"])
            .env("CARGO_INCREMENTAL", "0"),
        Profile::Debug => cmd.env("CARGO_INCREMENTAL", "1"),
    };
    for t in targets {
        match *t {
            "lib" => cmd.arg("--lib"),
            t => cmd.args(["--test", t]),
        };
    }
    let ran = exec::run(cmd, log, Duration::from_secs(3 * 3600), None)?;
    let text = std::fs::read_to_string(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let mut exes: Vec<Option<PathBuf>> = vec![None; targets.len()];
    let mut errors = Vec::new();
    for line in text.lines().filter(|l| l.starts_with('{')) {
        let Ok(v) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        match v["reason"].as_str() {
            Some("compiler-artifact") => {
                let (Some(exe), true) = (v["executable"].as_str(), v["profile"]["test"] == true)
                else {
                    continue;
                };
                let kinds = v["target"]["kind"].as_array().cloned().unwrap_or_default();
                let name = if kinds.iter().any(|k| k == "lib") {
                    "lib"
                } else {
                    v["target"]["name"].as_str().unwrap_or("")
                };
                if let Some(i) = targets.iter().position(|t| *t == name) {
                    exes[i] = Some(PathBuf::from(exe));
                }
            }
            Some("compiler-message") if v["message"]["level"] == "error" => {
                errors.push(compile_error(tree, &v["message"]));
            }
            _ => {}
        }
    }
    if !errors.is_empty() {
        return Ok((Outcome::Errors(errors), ran.cpu));
    }
    match (ran.exit, exes.iter().all(Option::is_some)) {
        (exec::Exit::Passed, true) => Ok((
            Outcome::Built(Built {
                targets: targets.to_vec(),
                exes: exes.into_iter().map(Option::unwrap).collect(),
            }),
            ran.cpu,
        )),
        _ => Err(format!(
            "cargo test --no-run in {} failed without a compiler error; see {}",
            tree.display(),
            log.display()
        )),
    }
}

fn compile_error(tree: &Path, msg: &Value) -> CompileError {
    let mut at = Vec::new();
    for s in msg["spans"].as_array().into_iter().flatten() {
        if s["is_primary"] != true {
            continue;
        }
        // A span inside a macro's expansion is placed at the outermost call in the tree.
        let mut span = s;
        let mut place = in_tree(tree, span);
        while !span["expansion"].is_null() {
            span = &span["expansion"]["span"];
            place = in_tree(tree, span).or(place);
        }
        at.extend(place);
    }
    CompileError {
        code: msg["code"]["code"].as_str().map(str::to_string),
        message: msg["message"].as_str().unwrap_or("").to_string(),
        rendered: msg["rendered"].as_str().unwrap_or("").to_string(),
        at,
    }
}

fn in_tree(tree: &Path, span: &Value) -> Option<(String, usize)> {
    let file = span["file_name"].as_str()?;
    let rel = match Path::new(file).strip_prefix(tree) {
        Ok(r) => r,
        Err(_) if Path::new(file).is_relative() => Path::new(file),
        Err(_) => return None,
    };
    let line = usize::try_from(span["line_start"].as_u64()?).ok()?;
    Some((rel.to_string_lossy().into_owned(), line))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A target leaves out the tests it names, and those below a directory it names.
    #[test]
    fn a_skip_is_a_name_or_a_directory() {
        assert!(skips("cases", "tests/cases/std/a.case"));
        assert!(!skips("cases", "tests/cases/cli/std.case"));
        assert!(skips("native", "corpus_accept_differential"));
        assert!(!skips("native", "corpus_accept_differential_2"));
        assert!(!skips("corpus", "accept/A.w"));
    }

    /// A sample is a fixed spread over the sorted names, as `WEIR_STD_BASE_N` picks; `Every`
    /// keeps the listing as it is.
    #[test]
    fn a_sample_is_spread_over_the_sorted_names() {
        let names: Vec<String> = (0..10).rev().map(|i| format!("t{i}")).collect();
        assert_eq!(sample(3, 1).candidates(names.clone()), ["t0", "t4", "t7"]);
        assert_eq!(sample(20, 5).candidates(names.clone()).len(), 10);
        assert_eq!(Cases::Every.candidates(names.clone()), names);
        assert_eq!(sample(3, 2).run(), NonZeroUsize::new(2));
        assert_eq!(Cases::Every.run(), None);
    }
}
