//! Testing one mutant: its selected tests in stages, each stage one process per target stopping
//! at its first failure, and the mutant stopping at its first failing stage. First the tests
//! that killed its function's other mutants, then this pass's killers so far and the tests the
//! branch added or edited, then the rest cheapest first in chunks that double in cost, the
//! monoliths last; a target with a sample (`compile::Cases`) runs only the cheapest few of the
//! rest. A process killed
//! at the memory cap fails; a timeout is judged only once every later stage has run without
//! failing.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

use crate::compile;
use crate::exec::{self, Cap, Death, Exit};
use crate::out::{Outcome, Reach, Sampled};
use crate::suite::{self, Env, Suite, TestRef};

pub struct Ctx<'a> {
    pub suite: &'a Suite,
    pub env: &'a Env,
    /// Threads each test process may use.
    pub threads: usize,
    /// The build the tests run from, whose speed scales the timeouts.
    pub profile: compile::Profile,
    /// Per function key, the tests (`target::name`) that killed its mutants, latest first.
    pub killers: &'a Mutex<BTreeMap<String, Vec<String>>>,
    /// The tests every mutant tries after its function's killers: those the branch added or
    /// edited, and each that has killed a mutant of this pass.
    pub early: &'a Mutex<BTreeSet<TestRef>>,
    pub logs: PathBuf,
}

pub struct Tested {
    pub outcome: Outcome,
    pub tests: usize,
    /// CPU seconds of its test processes.
    pub cpu: f64,
}

/// One test process: tests of one target.
#[derive(Debug, PartialEq, Eq)]
pub struct Stage {
    pub target: u16,
    pub tests: Vec<TestRef>,
}

/// A mutant's stages in order, and per selected target with a sample (`compile::Cases`),
/// (target, tests run, tests selected).
#[derive(Debug, PartialEq, Eq)]
pub struct Staged {
    pub stages: Vec<Stage>,
    pub sampled: Vec<(u16, usize, usize)>,
}

/// Unmutated CPU seconds from which a test runs after every cheaper one of any target: the tests
/// that walk all of std or every program in one `#[test]` (spikes/r11904-mutants finding 5).
const MONOLITH: f64 = 30.0;

/// The unmutated CPU seconds of a target's first chunk of the rest; each next chunk costs twice
/// the last, so a killer at cost c is met by about 2c, for a process start-up (0.4 s) per
/// doubling.
const FIRST_CHUNK: f64 = 4.0;

/// Orders `selected` (sorted): each tier of `own` in turn (the killers of mutants on its line,
/// then of its function: a site's mutants subsume each other, so its first killer likely kills
/// the rest), then those `early` holds, then the rest by target in chunks of doubling cost,
/// interleaved by what each target has spent so far, the tests of `MONOLITH` cost or more last;
/// of the rest of a target `cap` bounds, only the cheapest that many. `cost` is a test's
/// unmutated CPU seconds.
pub fn stages(
    selected: &[TestRef],
    cost: impl Fn(TestRef) -> f64,
    own: &[Vec<TestRef>],
    early: impl Fn(TestRef) -> bool,
    cap: impl Fn(u16) -> Option<NonZeroUsize>,
) -> Staged {
    let mut first: BTreeSet<TestRef> = BTreeSet::new();
    let mut stages = Vec::new();
    for tier in own {
        let tier: Vec<TestRef> = (tier.iter().copied())
            .filter(|t| selected.binary_search(t).is_ok() && !first.contains(t))
            .collect();
        first.extend(&tier);
        stages.extend(by_target(&tier, &cost));
    }
    let (second, rest): (Vec<TestRef>, Vec<TestRef>) = (selected.iter().copied())
        .filter(|t| !first.contains(t))
        .partition(|&t| early(t));
    stages.extend(by_target(&second, &cost));
    let mut ahead: BTreeMap<u16, usize> = BTreeMap::new();
    for s in &stages {
        *ahead.entry(s.target).or_default() += s.tests.len();
    }
    let mut by: BTreeMap<u16, Vec<TestRef>> = BTreeMap::new();
    for t in rest {
        by.entry(t.target).or_default().push(t);
    }
    let mut sampled = Vec::new();
    // (CPU of the target's chunks before it, its own CPU, the chunk).
    let mut chunks: Vec<(f64, f64, Stage)> = Vec::new();
    let mut heavy = Vec::new();
    for (target, mut tests) in by {
        tests.sort_by(|&a, &b| cost(a).total_cmp(&cost(b)).then(a.cmp(&b)));
        if let Some(n) = cap(target).map(NonZeroUsize::get) {
            let before = ahead.get(&target).copied().unwrap_or(0);
            sampled.push((target, before + n.min(tests.len()), before + tests.len()));
            tests.truncate(n);
        }
        let light = tests.partition_point(|&t| cost(t) < MONOLITH);
        heavy.extend(by_target(&tests[light..], &cost));
        tests.truncate(light);
        let (mut spent, mut budget) = (0.0, FIRST_CHUNK);
        let mut tests = tests.into_iter().peekable();
        while tests.peek().is_some() {
            let mut chunk = Vec::new();
            let mut sum = 0.0;
            while let Some(&t) = tests.peek()
                && (chunk.is_empty() || sum + cost(t) <= budget)
            {
                sum += cost(t);
                chunk.push(t);
                tests.next();
            }
            chunks.push((
                spent,
                sum,
                Stage {
                    target,
                    tests: chunk,
                },
            ));
            spent += sum;
            budget *= 2.0;
        }
    }
    for (&target, &n) in &ahead {
        if cap(target).is_some() && !sampled.iter().any(|s| s.0 == target) {
            sampled.push((target, n, n));
        }
    }
    sampled.sort_unstable();
    chunks.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)));
    stages.extend(chunks.into_iter().map(|c| c.2));
    heavy.sort_by(|a, b| group_cost(a, &cost).total_cmp(&group_cost(b, &cost)));
    stages.extend(heavy);
    Staged { stages, sampled }
}

fn group_cost(s: &Stage, cost: &impl Fn(TestRef) -> f64) -> f64 {
    s.tests.iter().map(|&t| cost(t)).sum()
}

/// `tests` by target, the target whose share costs least first.
fn by_target(tests: &[TestRef], cost: &impl Fn(TestRef) -> f64) -> Vec<Stage> {
    let mut by: BTreeMap<u16, Vec<TestRef>> = BTreeMap::new();
    for &t in tests {
        by.entry(t.target).or_default().push(t);
    }
    let mut v: Vec<Stage> = (by.into_iter())
        .map(|(target, mut tests)| {
            tests.sort();
            Stage { target, tests }
        })
        .collect();
    v.sort_by(|a, b| group_cost(a, cost).total_cmp(&group_cost(b, cost)));
    v
}

/// Runs `selected` (sorted) against the build `exes`, with `WEIR_SCHEMA_MUTANT=id` when the
/// mutant is a schema arm. `keys` name its line and its function in `killers`, tried in that
/// order; `tag` names its logs.
pub fn test(
    ctx: &Ctx,
    exes: &[PathBuf],
    id: Option<u32>,
    keys: &[&str],
    selected: &[TestRef],
    tag: &str,
) -> Result<Tested, String> {
    if selected.is_empty() {
        return Ok(Tested {
            outcome: Outcome::Missed(Reach::None),
            tests: 0,
            cpu: 0.0,
        });
    }
    let suite = ctx.suite;
    let own: Vec<Vec<TestRef>> = {
        let killers = ctx.killers.lock().unwrap_or_else(|p| p.into_inner());
        (keys.iter())
            .map(|key| {
                (killers.get(*key).into_iter().flatten())
                    .filter_map(|label| {
                        let (target, test) = label.split_once("::")?;
                        suite.find(target, test)
                    })
                    .collect()
            })
            .collect()
    };
    let staged = {
        let early = ctx.early.lock().unwrap_or_else(|p| p.into_inner());
        stages(
            selected,
            |t| suite.test(t).cpu,
            &own,
            |t| early.contains(&t),
            |t| compile::cases(suite.targets[usize::from(t)].name).run(),
        )
    };
    let (mut ran, mut cpu) = (0, 0.0);
    let mut timed_out = false;
    for (i, stage) in staged.stages.iter().enumerate() {
        let target = usize::from(stage.target);
        let group = &stage.tests;
        ran += group.len();
        let log = ctx.logs.join(format!("{tag}.{i}.log"));
        let r = run_group(ctx, &exes[target], id, group, &log, ctx.env.cap.as_deref())?;
        cpu += r.cpu;
        match r.exit {
            Exit::Passed => {
                let _ = std::fs::remove_file(&log);
            }
            Exit::Failed(death) => {
                let (killer, death) = match killer(suite, target, &log) {
                    None if death == Death::Cap => {
                        capped(ctx, &exes[target], id, target, group, &log)?
                    }
                    k => (k, death),
                };
                if let Some(k) = &killer {
                    let mut killers = ctx.killers.lock().unwrap_or_else(|p| p.into_inner());
                    for key in keys {
                        let list = killers.entry(key.to_string()).or_default();
                        list.retain(|x| x != k);
                        list.insert(0, k.clone());
                    }
                    let t = (k.split_once("::")).and_then(|(t, n)| suite.find(t, n));
                    let mut early = ctx.early.lock().unwrap_or_else(|p| p.into_inner());
                    early.extend(t);
                }
                return Ok(Tested {
                    outcome: Outcome::Caught {
                        killer,
                        how: death.how(),
                    },
                    tests: ran,
                    cpu,
                });
            }
            // A test that hangs says nothing of the others: a later stage may still fail (a
            // remembered killer that hangs under this mutant, backlog L33 item 16).
            Exit::TimedOut => timed_out = true,
        }
    }
    let outcome = if timed_out {
        Outcome::Timeout
    } else if staged.sampled.is_empty() {
        Outcome::Missed(Reach::Every)
    } else {
        Outcome::Missed(Reach::Sample(
            (staged.sampled.iter())
                .map(|&(t, run, of)| {
                    let target = &suite.targets[usize::from(t)];
                    Sampled {
                        target: target.name,
                        run,
                        of,
                        candidates: target.tests.len(),
                        listed: target.listed,
                    }
                })
                .collect(),
        ))
    };
    Ok(Tested {
        outcome,
        tests: ran,
        cpu,
    })
}

/// Names the test of `group` whose process the cap killed (the kill prints no failure): the one
/// libtest shows started and unfinished, as it does running one test at a time; else those `log`
/// does not show passing, halved until one is left, each half rerun under a cap fitted to its
/// tests' unmutated size so that a diverging one reaches it in seconds (a misfit only misnames
/// the killer: the mutant is caught already); a half that fails otherwise names its own killer.
/// `None` when both halves pass: only their sum reached the cap.
fn capped(
    ctx: &Ctx,
    exe: &Path,
    id: Option<u32>,
    target: usize,
    group: &[TestRef],
    log: &Path,
) -> Result<(Option<String>, Death), String> {
    let text = std::fs::read_to_string(log).unwrap_or_default();
    let started = (text.lines().last())
        .and_then(suite::libtest)
        .filter(|(_, result)| result.is_empty())
        .and_then(|(name, _)| ctx.suite.find(ctx.suite.targets[target].name, name));
    if let Some(t) = started {
        return Ok((Some(ctx.suite.label(t)), Death::Cap));
    }
    let mut left: Vec<TestRef> = (group.iter().copied())
        .filter(|&t| {
            let name = &ctx.suite.test(t).name;
            !text.lines().any(|l| suite::passed(l, name))
        })
        .collect();
    // Twice what the tests that may run at once took unmutated, and a gigabyte.
    let fitted = |half: &[TestRef]| {
        let mut rss: Vec<u64> = half.iter().map(|&t| ctx.suite.test(t).rss_kib).collect();
        rss.sort_unstable_by(|a, b| b.cmp(a));
        let top: u64 = rss.iter().take(ctx.threads).sum();
        (ctx.env.cap.as_deref()).map(|c| c.limited((1 << 30) + 2 * 1024 * top))
    };
    let half_log = log.with_extension("half.log");
    let mut death = Death::Cap;
    'halve: while left.len() > 1 {
        let b = left.split_off(left.len() / 2);
        for half in [std::mem::take(&mut left), b] {
            match run_group(ctx, exe, id, &half, &half_log, fitted(&half).as_ref())?.exit {
                Exit::Passed => continue,
                Exit::Failed(d) => {
                    if let Some(k) = killer(ctx.suite, target, &half_log) {
                        return Ok((Some(k), d));
                    }
                    death = d;
                    left = half;
                    continue 'halve;
                }
                Exit::TimedOut => break,
            }
        }
        return Ok((None, Death::Cap));
    }
    let _ = std::fs::remove_file(&half_log);
    Ok((left.first().map(|&t| ctx.suite.label(t)), death))
}

/// Runs `group` in one process under `cap`.
fn run_group(
    ctx: &Ctx,
    exe: &Path,
    id: Option<u32>,
    group: &[TestRef],
    log: &Path,
    cap: Option<&Cap>,
) -> Result<exec::Ran, String> {
    let names: Vec<&str> = (group.iter())
        .map(|&t| ctx.suite.test(t).name.as_str())
        .collect();
    let cpu: f64 = group.iter().map(|&t| ctx.suite.test(t).cpu).sum();
    let max: f64 = group
        .iter()
        .map(|&t| ctx.suite.test(t).cpu)
        .fold(0.0, f64::max);
    // The unmutated CPU time spread over the threads, plus the longest test in case it runs on
    // one, in this build's speed; five times that, and a minute for process start-up and load.
    let expect = (cpu / ctx.threads as f64 + max) * ctx.profile.slowdown();
    let timeout = Duration::from_secs_f64(60.0 + 5.0 * expect);
    run_tests(ctx.env, ctx.threads, exe, id, &names, log, timeout, cap)
}

/// Runs the tests `names` of `exe` in one process, stopping at the first failure.
#[allow(clippy::too_many_arguments)]
pub fn run_tests(
    env: &Env,
    threads: usize,
    exe: &Path,
    id: Option<u32>,
    names: &[&str],
    log: &Path,
    timeout: Duration,
    cap: Option<&Cap>,
) -> Result<exec::Ran, String> {
    let mut c = env.command(exe, threads);
    c.arg("--exact")
        .args(names)
        .args(["-Zunstable-options", "--fail-fast"]);
    if let Some(id) = id {
        c.env("WEIR_SCHEMA_MUTANT", id.to_string());
    }
    exec::run(c, log, timeout, cap)
}

/// The first failing test `log` names: libtest's `test <name> ... FAILED`, a custom harness's
/// `FAIL <name>`.
pub fn failed(log: &Path) -> Option<String> {
    first_failed(&std::fs::read_to_string(log).ok()?)
}

/// `failed`, of a log's text.
fn first_failed(text: &str) -> Option<String> {
    text.lines().find_map(|l| {
        let libtest = suite::libtest(l).filter(|(_, result)| *result == "FAILED");
        (libtest.map(|(name, _)| name))
            .or_else(|| l.strip_prefix("FAIL "))
            .map(|n| n.trim().to_string())
    })
}

/// `failed`, as a test of `target` labelled `target::name`.
fn killer(suite: &Suite, target: usize, log: &Path) -> Option<String> {
    let name = failed(log)?;
    let t = suite.targets[target].name;
    suite.find(t, &name).map(|r| suite.label(r))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(target: u16, test: u32) -> TestRef {
        TestRef { target, test }
    }

    /// Target 0: ten 1 s tests; target 1: tests 0..4 of 0.1 s and test 4 a 100 s monolith.
    fn cost(x: TestRef) -> f64 {
        match (x.target, x.test) {
            (0, _) => 1.0,
            (1, 4) => 100.0,
            _ => 0.1,
        }
    }

    fn selected() -> Vec<TestRef> {
        let mut v: Vec<TestRef> = (0..10).map(|i| t(0, i)).collect();
        v.extend((0..5).map(|i| t(1, i)));
        v
    }

    fn shape(s: &Staged) -> Vec<(u16, Vec<u32>)> {
        (s.stages.iter())
            .map(|s| (s.target, s.tests.iter().map(|t| t.test).collect()))
            .collect()
    }

    #[test]
    fn a_should_panic_test_is_read_by_its_own_name() {
        let line = "test a::stops - should panic ... ok";
        assert_eq!(suite::libtest(line), Some(("a::stops", "ok")));
        assert!(suite::passed(line, "a::stops"));
        assert!(suite::passed("ok   reject/R-x.w", "reject/R-x.w"));
        assert!(!suite::passed("test a::stops ... FAILED", "a::stops"));
        assert_eq!(suite::libtest("test a::stops ... "), Some(("a::stops", "")));
        assert_eq!(suite::libtest("test result: ok. 1 passed; 0 failed"), None);
        let log = "running 1 test\ntest a::stops - should panic ... FAILED\n";
        assert_eq!(first_failed(log).as_deref(), Some("a::stops"));
    }

    #[test]
    fn killers_first_then_early_then_doubling_chunks_and_monoliths_last() {
        // The line's killers, then the function's (one repeated, one not selected).
        let own = [vec![t(1, 0)], vec![t(0, 7), t(1, 0), t(9, 9)]];
        let early = |x: TestRef| x == t(1, 2) || x == t(0, 3);
        let s = stages(&selected(), cost, &own, early, |_| None);
        assert_eq!(
            shape(&s),
            [
                (1, vec![0]),
                (0, vec![7]),
                // The cheaper target's process first.
                (1, vec![2]),
                (0, vec![3]),
                // Each target's first chunk (4 s), then by CPU spent: target 1 is done at 0.2 s.
                (1, vec![1, 3]),
                (0, vec![0, 1, 2, 4]),
                (0, vec![5, 6, 8, 9]),
                (1, vec![4]),
            ]
        );
        assert!(s.sampled.is_empty());
    }

    #[test]
    fn a_sample_keeps_the_cheapest_of_the_rest_and_says_so() {
        let cheap = |x: TestRef| {
            if x.target == 0 {
                f64::from(10 - x.test)
            } else {
                0.1
            }
        };
        let cap = |x: u16| (x == 0).then(|| NonZeroUsize::new(3).unwrap());
        let early = |x: TestRef| x == t(0, 0);
        let s = stages(&selected(), cheap, &[], early, cap);
        assert_eq!(
            shape(&s),
            [
                (0, vec![0]),
                (1, vec![0, 1, 2, 3, 4]),
                (0, vec![9, 8]),
                (0, vec![7])
            ]
        );
        // The early test and three of the nine others ran, of ten selected.
        assert_eq!(s.sampled, [(0, 4, 10)]);
        // A sampled target is said to be one when its selection fits under the cap, or ran
        // first whole.
        let s = stages(
            &selected(),
            cheap,
            &[vec![t(1, 0), t(1, 1), t(1, 2), t(1, 3), t(1, 4)]],
            |_| false,
            |_| NonZeroUsize::new(10),
        );
        assert_eq!(s.sampled, [(0, 10, 10), (1, 5, 5)]);
    }

    #[test]
    fn a_killer_not_selected_runs_nowhere() {
        let s = stages(
            &[t(0, 1)],
            cost,
            &[vec![t(0, 2)]],
            |x| x == t(0, 3),
            |_| None,
        );
        assert_eq!(shape(&s), [(0, vec![1])]);
    }
}
