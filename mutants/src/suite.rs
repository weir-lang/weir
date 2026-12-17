//! The tests every mutant answers to, and what each of them reaches: the unmutated schema build
//! runs each test alone, in a process of its own, with `WEIR_SCHEMA_REACH` naming a file the
//! runtime (and every `weir` the test starts, which inherits the variable) appends each function
//! and site it reaches to (`schema.rs`). That run is also the baseline: a test that fails
//! unmutated, or reaches the memory cap, stops the pass, and the tests the last pass saw fail,
//! then the cheapest, run first, so a red suite stops it within minutes.
//!
//! Each test's recording is kept under the checkout's `target/weir-mutants/record/` and reused by
//! a later pass while everything its run depended on is unchanged (`inputs.rs`): what it read is
//! the whole tree by default, or, with `WEIR_MUTANTS_TRACE=on` and strace installed, what it
//! read, traced with `strace -f` (`TRACE_VAR`). A pass that reuses re-records a sample of the reused tests (the canary: 2
//! percent, at least 20, none over a minute of CPU; chosen by the tree's key, so one tree always
//! samples the same tests) and fails if any reaches other sites than its kept recording says, for
//! a stale recording would let a mutant go untested. `--rerecord` records every test again. Each
//! test's cost and reach go to `mutants.out/record.tsv`.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use crate::compile::{self, Built};
use crate::exec::{self, Cap, Death, Exit};
use crate::inputs::{self, Hasher, Interner, Reads, States, Use};
use crate::schema::Plan;
use crate::sources::Sources;
use crate::store::{self, Kept, Store};

/// libtest's `--skip`, also every custom harness's: the corpus-wide sweeps, which `just check`
/// runs. The parser's (src/surface/read/parse/tests/sweep.rs) were half the unmutated test time; the
/// incremental check's (tests/incremental/sweep.rs, decision 347) compare a reused check with a
/// cold one, which a checker mutant changes alike (decisions 4571, 4753). `scripts/harness.py
/// lint` fails on a corpus loop outside a `sweep.rs` in a target of `TARGETS`.
const SKIP: &str = "sweep::";

/// `on` traces what each recorded test reads, so a kept recording outlives a change it did not
/// read; by default a recording is keyed by the whole tree. Tracing cost 6,167 CPU-s against
/// 4,506 on the cold record phase at a0cfeff10 (decision 12195), most of it the surface harness
/// reading every corpus case in each process; with an exact selection reading its cases alone
/// (6fc3e46dd) a sample of 30 tests a target measured +2 to +36 percent a target, about 10
/// percent in all, short of the 10 percent the default was to cost (decision 12371).
pub const TRACE_VAR: &str = "WEIR_MUTANTS_TRACE";

/// Threads each recording's test process gets: part of every kept recording's key.
pub const RECORD_THREADS: usize = 4;

/// Where the kept recording lives, from the checkout's root.
const STORE: &str = "target/weir-mutants/record/recording";

/// What this driver's recording means: a change to how sites are probed or reach is recorded or
/// keyed changes the global key.
const DRIVER: [&str; 6] = [
    include_str!("schema.rs"),
    include_str!("runtime.rs.in"),
    include_str!("suite.rs"),
    include_str!("inputs.rs"),
    include_str!("store.rs"),
    include_str!("sources.rs"),
];

pub struct Test {
    pub name: String,
    /// CPU seconds of its unmutated run, its children included.
    pub cpu: f64,
    /// Largest resident size of its unmutated run, its children's included, in KiB.
    pub rss_kib: u64,
}

pub struct Target {
    pub name: &'static str,
    /// Its candidates (`compile::Cases`): every test it runs, or its sample.
    pub tests: Vec<Test>,
    /// How many tests it runs in all, of which `tests` are the candidates.
    pub listed: usize,
    /// The test processes this pass's recording ran here, and their CPU seconds.
    pub spent: (usize, f64),
    pub index: HashMap<String, u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TestRef {
    pub target: u16,
    pub test: u32,
}

pub struct Suite {
    pub targets: Vec<Target>,
    /// Whether the recording traced what each test read (else the whole tree keyed it).
    pub traced: bool,
    /// Per reach index (`Plan::bit`), the tests that reach it, sorted.
    reaching: Vec<Vec<TestRef>>,
}

impl Suite {
    pub fn test(&self, t: TestRef) -> &Test {
        &self.targets[usize::from(t.target)].tests[t.test as usize]
    }

    pub fn all(&self) -> Vec<TestRef> {
        let mut v = Vec::new();
        for (ti, t) in self.targets.iter().enumerate() {
            for i in 0..t.tests.len() {
                v.push(TestRef {
                    target: u16::try_from(ti).expect("few targets"),
                    test: u32::try_from(i).expect("fewer than 2^32 tests"),
                });
            }
        }
        v
    }

    pub fn find(&self, target: &str, test: &str) -> Option<TestRef> {
        let ti = self.targets.iter().position(|t| t.name == target)?;
        Some(TestRef {
            target: u16::try_from(ti).ok()?,
            test: *self.targets[ti].index.get(test)?,
        })
    }

    pub fn label(&self, t: TestRef) -> String {
        format!(
            "{}::{}",
            self.targets[usize::from(t.target)].name,
            self.test(t).name
        )
    }

    /// The tests that reached reach index `bit`, sorted.
    pub fn reaching(&self, bit: usize) -> &[TestRef] {
        self.reaching.get(bit).map_or(&[], Vec::as_slice)
    }

    /// The tests a mutant runs, sorted: those that reached what it changes (`Plan::reach`, as a
    /// reach index), or every test when nothing of it was recorded.
    pub fn select(&self, bit: Option<usize>) -> Vec<TestRef> {
        match bit {
            Some(b) => self.reaching(b).to_vec(),
            None => self.all(),
        }
    }
}

/// The environment every test process gets: what `.cargo/config.toml`'s `[env]` sets for
/// `cargo test`, and the thread counts.
pub struct Env {
    pub vars: Vec<(String, String)>,
    pub cwd: PathBuf,
    /// `XDG_CACHE_HOME` of every test process (`cache_dir`): the pass neither reads nor fills
    /// the user's cache of accepted checks, and mutants of the cache's own logic are tested.
    pub cache: PathBuf,
    /// The memory cap each test process runs under, if any.
    pub cap: Option<Arc<Cap>>,
}

/// What libtest says of a test on `line`, `test <name> ... <result>`: the name, less the
/// ` - should panic` libtest adds for a `#[should_panic]` test, and the result, empty while the
/// test runs.
pub fn libtest(line: &str) -> Option<(&str, &str)> {
    let (name, result) = line.strip_prefix("test ")?.split_once(" ... ")?;
    Some((name.strip_suffix(" - should panic").unwrap_or(name), result))
}

/// Whether `line` says test `name` passed: libtest's line, or a custom harness's `ok   <name>`.
pub fn passed(line: &str, name: &str) -> bool {
    libtest(line) == Some((name, "ok")) || line.strip_prefix("ok   ") == Some(name)
}

/// The pass's own cache directory under its `scratch`, made once and shared by its tests.
pub fn cache_dir(scratch: &Path) -> Result<PathBuf, String> {
    let dir = scratch.join("cache");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    Ok(dir)
}

impl Env {
    pub fn command(&self, exe: &Path, threads: usize) -> Command {
        self.wrapped(&[], exe, threads)
    }

    /// `command` run by `wrapper` (a program and its arguments), which runs `exe` itself.
    fn wrapped(&self, wrapper: &[OsString], exe: &Path, threads: usize) -> Command {
        let mut c = match wrapper.split_first() {
            Some((prog, args)) => {
                let mut c = Command::new(prog);
                c.args(args).arg(exe);
                c
            }
            None => Command::new(exe),
        };
        c.current_dir(&self.cwd)
            .envs(self.vars.iter().map(|(k, v)| (k, v)))
            .env("WEIR_TEST_JOBS", threads.to_string())
            .env("RUST_TEST_THREADS", threads.to_string())
            .env("XDG_CACHE_HOME", &self.cache)
            .env_remove("WEIR_SCHEMA_MUTANT")
            .env_remove("WEIR_SCHEMA_REACH")
            .env_remove("WEIR_BLESS");
        c
    }

    /// Runs a test process `c` (from `command`) under the cap.
    pub fn run(&self, c: Command, log: &Path, timeout: Duration) -> Result<exec::Ran, String> {
        exec::run(c, log, timeout, self.cap.as_deref())
    }
}

/// `KEY = "value"` lines of `.cargo/config.toml`'s `[env]` table.
pub fn config_env(tree: &Path) -> Result<Vec<(String, String)>, String> {
    let path = tree.join(".cargo/config.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut vars = Vec::new();
    let mut in_env = false;
    for line in text.lines().map(str::trim) {
        if line.starts_with('[') {
            in_env = line == "[env]";
            continue;
        }
        if !in_env || line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (k, v) = line
            .split_once('=')
            .ok_or_else(|| format!("{}: `{line}` in [env]", path.display()))?;
        let v = v.trim();
        let v = (v.strip_prefix('"').and_then(|v| v.strip_suffix('"')))
            .ok_or_else(|| format!("{}: [env] {k} is not a plain string", path.display()))?;
        vars.push((k.trim().to_string(), v.to_string()));
    }
    Ok(vars)
}

/// Every test of target `name`'s `exe` the pass runs: listed, minus ignored ones, sweeps and the
/// target's `skip`, then its candidates (`compile::Cases`); and how many there were before those.
fn list(env: &Env, name: &str, exe: &Path) -> Result<(Vec<String>, usize), String> {
    let names = |ignored: bool| -> Result<Vec<String>, String> {
        let mut c = env.command(exe, 1);
        c.args(["--list", "--format", "terse"]);
        if ignored {
            c.arg("--ignored");
        }
        let out = c.output().map_err(|e| format!("{}: {e}", exe.display()))?;
        if !out.status.success() {
            return Err(format!(
                "{} --list failed:\n{}",
                exe.display(),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        Ok((String::from_utf8_lossy(&out.stdout).lines())
            .filter_map(|l| l.strip_suffix(": test"))
            .map(str::to_string)
            .collect())
    };
    let ignored: BTreeSet<String> = names(true)?.into_iter().collect();
    let run: Vec<String> = (names(false)?.into_iter())
        .filter(|n| {
            !ignored.contains(n) && !n.contains(SKIP) && !compile::skipped(name).contains(&&**n)
        })
        .collect();
    let listed = run.len();
    Ok((compile::cases(name).candidates(run), listed))
}

/// What a recording pass is given.
pub struct Options<'a> {
    /// The checkout.
    pub root: &'a Path,
    /// Its scratch copy the schema build was made in; the tests run there.
    pub tree: &'a Path,
    /// What that build compiled.
    pub sources: &'a Sources,
    pub plan: &'a Plan,
    /// Test processes at once, and threads each.
    pub workers: usize,
    pub threads: usize,
    /// Where reach files, traces and logs go.
    pub scratch: &'a Path,
    /// `mutants.out/record.tsv`.
    pub report: &'a Path,
    /// `--rerecord`: reuse nothing.
    pub fresh: bool,
    /// Each test's CPU seconds in the last pass's `record.tsv`, for the order of a recording no
    /// kept one answers for.
    pub known: &'a HashMap<store::Name, f64>,
}

/// How a pass learns what a test read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Keying {
    /// `strace -f`: each path it named.
    Traced,
    /// The whole tree.
    Tree,
}

/// Why a test process runs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Job {
    /// To record it, traced when the pass traces.
    Record,
    /// To check its reused recording, untraced.
    Canary,
}

/// A test's run, or why it failed.
type Recorded = Result<(Ran, Option<Traced>), String>;

/// One test's run: its CPU seconds, largest resident size (KiB) and the reach indices it marked.
struct Ran {
    cpu: f64,
    rss_kib: u64,
    bits: Vec<usize>,
}

/// What a traced run read and wrote, its inputs as a shared set of codes (`None` when they
/// cannot be kept: a path the trace could not place, or one the store cannot hold).
struct Traced {
    inputs: Option<Arc<[u32]>>,
    written: BTreeSet<String>,
}

impl Traced {
    fn new(r: Reads, states: &Mutex<States>) -> Traced {
        let known = !r.opaque && r.inputs.iter().all(|(_, p)| store::keepable(p));
        let inputs = known.then(|| {
            let mut s = states.lock().unwrap_or_else(|p| p.into_inner());
            let codes = (r.inputs.iter())
                .map(|(u, p)| s.names.code(*u, p))
                .collect();
            s.names.set(codes)
        });
        Traced {
            inputs,
            written: r.written,
        }
    }
}

/// How a test's recording was had.
#[derive(Clone, Copy)]
enum How {
    Recorded,
    Reused,
    Canary,
}

/// A test's recording in this pass.
struct Entry {
    cpu: f64,
    rss_kib: u64,
    /// Reach indices, sorted.
    bits: Vec<usize>,
    how: How,
    /// What to keep of it, if it can be checked again.
    kept: Option<(u128, Option<Arc<[u32]>>)>,
}

/// Lists every target's tests and records each that no kept recording answers for, alone on the
/// unmutated build, `workers` at a time with `threads` threads each.
pub fn record(env: &Env, built: &Built, o: &Options) -> Result<Suite, String> {
    let mut targets = Vec::new();
    for (&name, exe) in built.targets.iter().zip(&built.exes) {
        let (names, listed) = list(env, name, exe)?;
        targets.push(Target {
            name,
            listed,
            spent: (0, 0.0),
            index: (names.iter().enumerate())
                .map(|(i, n)| (n.clone(), u32::try_from(i).expect("few tests")))
                .collect(),
            tests: (names.into_iter())
                .map(|name| Test {
                    name,
                    cpu: 0.0,
                    rss_kib: 0,
                })
                .collect(),
        });
    }
    let mut suite = Suite {
        targets,
        traced: false,
        reaching: Vec::new(),
    };
    let all = suite.all();
    let dir = o.scratch.join("record");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let keying = if std::env::var_os(TRACE_VAR).is_some_and(|v| v == "on") && strace_works(&dir) {
        Keying::Traced
    } else {
        Keying::Tree
    };
    let old = Store::load(&o.root.join(STORE));
    let seen = old.as_ref().map_or_else(Vec::new, |s| s.paths.clone());
    let mut states = States::new(o.tree, Interner::new(seen));
    let global = global_key(o.tree, o.sources, o.threads, env);
    let compile: Vec<Option<u128>> = (0..built.exes.len())
        .map(|t| o.sources.compiled(t))
        .collect();

    // What this plan records, by identity, and what a kept recording's indices are now.
    let live: Vec<usize> = (0..o.plan.bits())
        .filter(|&b| o.plan.identity(b).is_some())
        .collect();
    let ids: Vec<String> = live.iter().filter_map(|&b| o.plan.identity(b)).collect();
    let bit_of: HashMap<&str, usize> = ids
        .iter()
        .map(String::as_str)
        .zip(live.iter().copied())
        .collect();
    let usable = old.as_ref().filter(|s| {
        let have: HashSet<&str> = s.ids.iter().map(String::as_str).collect();
        !o.fresh && s.global == global && bit_of.keys().all(|i| have.contains(i))
    });
    let remap: Vec<Option<usize>> = usable.map_or_else(Vec::new, |s| {
        s.ids
            .iter()
            .map(|i| bit_of.get(i.as_str()).copied())
            .collect()
    });
    let label = |t: TestRef| -> (String, String) {
        let target = &suite.targets[usize::from(t.target)];
        (
            target.name.to_string(),
            target.tests[t.test as usize].name.clone(),
        )
    };

    // Each test reused, or queued.
    let mut entries: Vec<Option<Entry>> = (0..all.len()).map(|_| None).collect();
    let mut jobs: Vec<(usize, Job)> = Vec::new();
    let mut reusable = Vec::new();
    for (i, &t) in all.iter().enumerate() {
        let c = compile[usize::from(t.target)];
        let kept = usable.and_then(|s| s.tests.get(&label(t)));
        match (c, kept) {
            (Some(c), Some(k))
                if k.key == test_key(global, c, k.inputs.as_deref(), &mut states) =>
            {
                let mut bits: Vec<usize> = (k.reach.iter())
                    .filter_map(|&x| remap.get(x as usize).copied().flatten())
                    .collect();
                bits.sort_unstable();
                entries[i] = Some(Entry {
                    cpu: k.cpu,
                    rss_kib: k.rss_kib,
                    bits,
                    how: How::Reused,
                    kept: Some((k.key, k.inputs.clone())),
                });
                reusable.push(i);
            }
            _ => jobs.push((i, Job::Record)),
        }
    }
    let sample = canary(&reusable, global, |i| {
        let (target, name) = label(all[i]);
        (
            format!("{target}::{name}"),
            entries[i].as_ref().map_or(0.0, |e| e.cpu),
        )
    });
    jobs.extend(sample.iter().map(|&i| (i, Job::Canary)));
    let prior = |i: usize| old.as_ref().and_then(|s| s.tests.get(&label(all[i])));
    let queues = order(
        &jobs,
        |i| {
            prior(i)
                .map(|k| k.cpu)
                .or_else(|| o.known.get(&label(all[i])).copied())
        },
        |i| {
            old.as_ref()
                .is_some_and(|s| s.failed.contains(&label(all[i])))
        },
        // The library's unit tests hold the few that run for minutes.
        |i| suite.targets[usize::from(all[i].target)].name == "lib",
        o.workers,
    );
    println!(
        "weir-mutants: {} tests: {} recordings reused, {} to record ({}), {} reused re-recorded as a canary",
        all.len(),
        reusable.len(),
        jobs.len() - sample.len(),
        match keying {
            Keying::Traced => "their reads traced",
            Keying::Tree => "untraced: keyed by the whole tree; WEIR_MUTANTS_TRACE=on traces",
        },
        sample.len()
    );

    let (next_long, next_rest) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let workers = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let results: Mutex<Vec<(usize, Job, Recorded)>> = Mutex::new(Vec::new());
    let trees = {
        let canon = std::fs::canonicalize(o.tree).unwrap_or_else(|_| o.tree.to_path_buf());
        [o.tree.to_path_buf(), canon]
    };
    let shared = Mutex::new(states);
    std::thread::scope(|s| {
        for _ in 0..o.workers {
            s.spawn(|| {
                let take = |q: &[usize], next: &AtomicUsize| {
                    q.get(next.fetch_add(1, Ordering::Relaxed)).copied()
                };
                let (long, rest) = (
                    (&queues.long[..], &next_long),
                    (&queues.rest[..], &next_rest),
                );
                let (first, then) = if workers.fetch_add(1, Ordering::Relaxed) < queues.long_workers
                {
                    (long, rest)
                } else {
                    (rest, long)
                };
                while !stop.load(Ordering::Relaxed) {
                    let Some(k) = take(first.0, first.1).or_else(|| take(then.0, then.1)) else {
                        break;
                    };
                    let (i, job) = jobs[k];
                    let t = all[i];
                    let trace = job == Job::Record && keying == Keying::Traced;
                    let run = |trace: bool| {
                        run_one(
                            env,
                            &built.exes[usize::from(t.target)],
                            &suite.test(t).name,
                            o.threads,
                            &dir.join(k.to_string()),
                            trace.then_some(&trees[..]),
                        )
                    };
                    let mut r = run(trace);
                    // A test the tracer upsets (one timing its own syscalls) is recorded
                    // untraced, keyed by the whole tree.
                    if trace && r.is_err() && !stop.load(Ordering::Relaxed) {
                        r = run(false);
                    }
                    if r.is_err() {
                        // The first failure stops the phase at once; a test it kills ran for
                        // nothing.
                        if stop.swap(true, Ordering::Relaxed) {
                            break;
                        }
                        exec::kill_all();
                    }
                    let n = done.fetch_add(1, Ordering::Relaxed) + 1;
                    if n % 500 == 0 || n == jobs.len() {
                        eprintln!("weir-mutants: recorded {n} of {} tests", jobs.len());
                    }
                    let r = r.map(|(ran, reads)| (ran, reads.map(|r| Traced::new(r, &shared))));
                    results
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .push((i, job, r));
                }
            });
        }
    });

    let mut states = shared.into_inner().unwrap_or_else(|p| p.into_inner());
    let mut failed = BTreeSet::new();
    let mut stale = Vec::new();
    let mut written = BTreeSet::new();
    let results = results.into_inner().unwrap_or_else(|p| p.into_inner());
    let processes = results.len();
    let mut spent = 0.0;
    let mut by_target = vec![(0, 0.0); suite.targets.len()];
    for (i, job, r) in results {
        let t = all[i];
        by_target[usize::from(t.target)].0 += 1;
        let (ran, traced) = match r {
            Ok(ran) => ran,
            Err(e) => {
                failed.insert((suite.label(t), e));
                entries[i] = None;
                continue;
            }
        };
        spent += ran.cpu;
        by_target[usize::from(t.target)].1 += ran.cpu;
        let mut bits: Vec<usize> = ran
            .bits
            .iter()
            .copied()
            .filter(|&b| b < o.plan.bits())
            .collect();
        bits.sort_unstable();
        bits.dedup();
        match job {
            Job::Canary => {
                let e = entries[i].as_mut().expect("a canary is a reused test");
                if e.bits != bits {
                    let kept: BTreeSet<usize> = e.bits.iter().copied().collect();
                    let now: BTreeSet<usize> = bits.iter().copied().collect();
                    let name = |b: &usize| o.plan.identity(*b).unwrap_or_default();
                    let gone: Vec<String> = kept.difference(&now).map(name).collect();
                    let new: Vec<String> = now.difference(&kept).map(name).collect();
                    stale.push(format!(
                        "{}: kept {} it no longer reaches, reaches {} the kept recording lacks",
                        suite.label(t),
                        list_or_none(&gone),
                        list_or_none(&new)
                    ));
                    entries[i] = None;
                } else {
                    e.how = How::Canary;
                    e.cpu = ran.cpu;
                    e.rss_kib = ran.rss_kib;
                }
            }
            Job::Record => {
                let (inputs, wrote) = match traced {
                    Some(tr) => {
                        let wrote = !tr.written.is_empty();
                        written.extend(tr.written);
                        (tr.inputs, wrote)
                    }
                    None => (None, false),
                };
                let kept = (compile[usize::from(t.target)].filter(|_| !wrote))
                    .map(|c| (test_key(global, c, inputs.as_deref(), &mut states), inputs));
                entries[i] = Some(Entry {
                    cpu: ran.cpu,
                    rss_kib: ran.rss_kib,
                    bits,
                    how: How::Recorded,
                    kept,
                });
            }
        }
    }
    let by: Vec<String> = (suite.targets.iter().zip(&by_target))
        .filter(|(_, n)| n.0 > 0)
        .map(|(t, n)| format!("{} {} in {:.0}", t.name, n.0, n.1))
        .collect();
    println!(
        "weir-mutants: the recording ran {processes} test processes, {spent:.0} CPU-s ({})",
        by.join(", ")
    );
    // A test that read what another wrote in the tree has a key of the tree as the writer left
    // it: it is not kept, nor is one keyed by the whole tree when any test wrote in it.
    let mut hazards = 0;
    for e in entries.iter_mut().flatten() {
        let touched = match &e.kept {
            Some((_, Some(inputs))) => {
                (inputs.iter()).any(|&c| written.contains(states.names.decode(c).1))
            }
            Some((_, None)) => !written.is_empty(),
            None => false,
        };
        if touched {
            e.kept = None;
            hazards += 1;
        }
    }
    if !written.is_empty() {
        println!(
            "weir-mutants: tests wrote {} paths of the tree; {hazards} recordings that read them are not kept",
            written.len()
        );
    }

    // Keep what was had, the failures too, before judging the pass.
    let bit_ix: HashMap<usize, u32> = live
        .iter()
        .enumerate()
        .map(|(ix, &b)| (b, u32::try_from(ix).expect("few reach indices")))
        .collect();
    let mut keep = Store {
        global,
        ids,
        paths: states.names.paths().to_vec(),
        ..Store::default()
    };
    for (i, e) in entries.iter().enumerate() {
        let (Some(e), (target, name)) = (e, label(all[i])) else {
            continue;
        };
        let Some((key, inputs)) = &e.kept else {
            continue;
        };
        if store::keepable(&target) && store::keepable(&name) {
            keep.tests.insert(
                (target, name),
                Kept {
                    key: *key,
                    cpu: e.cpu,
                    rss_kib: e.rss_kib,
                    reach: e.bits.iter().map(|b| bit_ix[b]).collect(),
                    inputs: inputs.clone(),
                },
            );
        }
    }
    for (label, _) in &failed {
        if let Some((target, name)) = label.split_once("::") {
            keep.failed.insert((target.to_string(), name.to_string()));
        }
    }
    keep.save(&o.root.join(STORE))?;
    write_report(o, &suite, &all, &entries)?;

    let (mut reaching, mut largest) = (vec![Vec::new(); o.plan.bits()], None::<(u64, TestRef)>);
    for (i, e) in entries.iter().enumerate() {
        let Some(e) = e else { continue };
        let t = all[i];
        for &b in &e.bits {
            reaching[b].push(t);
        }
        let test = &mut suite.targets[usize::from(t.target)].tests[t.test as usize];
        test.cpu = e.cpu;
        test.rss_kib = e.rss_kib;
        if largest.is_none_or(|(r, _)| e.rss_kib > r) {
            largest = Some((e.rss_kib, t));
        }
    }
    if let Some((rss, t)) = largest {
        println!(
            "weir-mutants: largest unmutated test process {:.2} GiB resident ({})",
            rss as f64 / f64::from(1 << 20),
            suite.label(t)
        );
    }
    if !failed.is_empty() {
        let lines: Vec<String> = failed.iter().map(|(l, e)| format!("{l}: {e}")).collect();
        return Err(format!(
            "{} tests fail unmutated (logs under {}):\n{}",
            failed.len(),
            dir.display(),
            lines.join("\n")
        ));
    }
    if !stale.is_empty() {
        return Err(format!(
            "the canary found {} of {} reused recordings stale (dropped; rerun the pass, and report the inputs keying missed):\n{}",
            stale.len(),
            sample.len(),
            stale.join("\n")
        ));
    }
    if !sample.is_empty() {
        println!(
            "weir-mutants: canary: {} reused recordings re-recorded, each as kept",
            sample.len()
        );
    }
    suite.reaching = reaching;
    suite.traced = keying == Keying::Traced;
    for (t, n) in suite.targets.iter_mut().zip(by_target) {
        t.spent = n;
    }
    Ok(suite)
}

/// Kept CPU seconds from which a recording starts at once on a worker of its own: left to the
/// cheapest-first order, a test this long is the phase's tail.
const LONG: f64 = 60.0;

/// The record phase's queues, as indices into its jobs.
#[derive(Debug, PartialEq)]
struct Queues {
    /// The jobs known to cost over `LONG`, longest first, then those never measured of a target
    /// whose tests may run for minutes (`heavy`).
    long: Vec<usize>,
    /// The others: the tests the last pass saw fail, then those never measured (the likeliest
    /// to fail), then the cheapest.
    rest: Vec<usize>,
    /// The workers that take `long` first, each starting one: one per long job, all workers but
    /// one at most, so a red suite still fails within the first minute. Every worker takes the
    /// other queue once its own is empty.
    long_workers: usize,
}

/// Orders the record phase's `jobs` (test index, why) by `cost` (kept or last pass's CPU
/// seconds, if known), `failed` (the last pass saw it fail) and `heavy` (its target holds tests
/// that run for minutes) over `workers` workers.
fn order(
    jobs: &[(usize, Job)],
    cost: impl Fn(usize) -> Option<f64>,
    failed: impl Fn(usize) -> bool,
    heavy: impl Fn(usize) -> bool,
    workers: usize,
) -> Queues {
    let (mut long, mut rest): (Vec<usize>, Vec<usize>) = (0..jobs.len()).partition(|&k| {
        let i = jobs[k].0;
        !failed(i) && cost(i).map_or(heavy(i), |c| c > LONG)
    });
    let cpu = |k: usize| cost(jobs[k].0).unwrap_or(0.0);
    let unknown = |k: usize| cost(jobs[k].0).is_none();
    long.sort_by(|&a, &b| {
        (unknown(a).cmp(&unknown(b)))
            .then(cpu(b).total_cmp(&cpu(a)))
            .then(jobs[a].0.cmp(&jobs[b].0))
    });
    rest.sort_by(|&a, &b| {
        let key = |k: usize| (!failed(jobs[k].0), !unknown(k));
        key(a)
            .cmp(&key(b))
            .then(cpu(a).total_cmp(&cpu(b)))
            .then(jobs[a].0.cmp(&jobs[b].0))
    });
    Queues {
        long_workers: long.len().min(workers.saturating_sub(1)),
        long,
        rest,
    }
}

fn list_or_none(v: &[String]) -> String {
    if v.is_empty() {
        "nothing".into()
    } else {
        v.join(", ")
    }
}

/// The reused tests (`reusable`, indices) re-recorded to check them: 2 percent, at least 20,
/// those first in an order the tree's key fixes; one costing over a minute (`cost`: its label and
/// CPU seconds) is never drawn.
fn canary(reusable: &[usize], global: u128, cost: impl Fn(usize) -> (String, f64)) -> Vec<usize> {
    let want = (reusable.len().div_ceil(50)).max(20);
    let mut drawn: Vec<(u128, usize)> = (reusable.iter().copied())
        .filter_map(|i| {
            let (label, cpu) = cost(i);
            (cpu <= 60.0).then(|| (Hasher::new().u128(global).str(&label).finish(), i))
        })
        .collect();
    drawn.sort_unstable();
    drawn.into_iter().take(want).map(|(_, i)| i).collect()
}

/// Whether `strace -f` can trace a child here (it is installed and ptrace is allowed).
fn strace_works(dir: &Path) -> bool {
    Command::new("strace")
        .args(["-f", "-qq", "--seccomp-bpf", "-e", "trace=%file", "-o"])
        .arg(dir.join("probe.trace"))
        .arg("true")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// The key every test's depends on (`inputs.rs`): this driver, the toolchain, the environment
/// the tests run in (with `threads` threads each) and the library's and build's files as built
/// (`Sources::global`).
fn global_key(tree: &Path, sources: &Sources, threads: usize, env: &Env) -> u128 {
    let mut h = Hasher::new();
    for d in DRIVER {
        h.str(d);
    }
    let rustc = Command::new("rustc")
        .arg("-vV")
        .current_dir(tree)
        .output()
        .map(|out| String::from_utf8_lossy(&out.stdout).into_owned())
        .unwrap_or_default();
    h.str(&rustc).str(&threads.to_string());
    for (k, v) in &env.vars {
        h.str(k).str(v);
    }
    h.u128(sources.global());
    h.finish()
}

/// Of the tests `wanted` (its target's index in the build, and its name), what each reached by
/// its kept recording (`Plan::identity`s), for each whose recording still stands for `tree` as
/// built (`sources`): what `--only-test` selects by without recording.
pub fn kept_reach(
    root: &Path,
    tree: &Path,
    sources: &Sources,
    env: &Env,
    wanted: &[(usize, store::Name)],
) -> HashMap<store::Name, BTreeSet<String>> {
    let Some(kept) = Store::load(&root.join(STORE)) else {
        return HashMap::new();
    };
    let global = global_key(tree, sources, RECORD_THREADS, env);
    if kept.global != global {
        return HashMap::new();
    }
    let mut states = States::new(tree, Interner::new(kept.paths.clone()));
    (wanted.iter())
        .filter_map(|(t, name)| {
            let k = kept.tests.get(name)?;
            let c = sources.compiled(*t)?;
            (k.key == test_key(global, c, k.inputs.as_deref(), &mut states)).then(|| {
                let reached = (k.reach.iter())
                    .filter_map(|&x| kept.ids.get(x as usize).cloned())
                    .collect();
                (name.clone(), reached)
            })
        })
        .collect()
}

/// A test's key: the global key, its target's compile key and the state of what it read, or of
/// the whole tree when that is not known.
fn test_key(global: u128, compile: u128, inputs: Option<&[u32]>, states: &mut States) -> u128 {
    let mut h = Hasher::new();
    h.u128(global).u128(compile);
    match inputs {
        Some(inputs) => {
            for &code in inputs {
                let k = states.of(code);
                let (used, path) = states.names.decode(code);
                h.str(match used {
                    Use::Read => "r",
                    Use::List => "l",
                })
                .str(path)
                .u128(k);
            }
        }
        None => {
            h.str("tree").u128(states.rest());
        }
    }
    h.finish()
}

/// Writes `mutants.out/record.tsv`: per test its target, name, unmutated CPU seconds, largest
/// resident KiB, the mutated functions and sites it reached, and whether this pass recorded it.
fn write_report(
    o: &Options,
    suite: &Suite,
    all: &[TestRef],
    entries: &[Option<Entry>],
) -> Result<(), String> {
    let mut out = String::from("target\ttest\tcpu_s\trss_kib\tfunctions\tsites\trecording\n");
    let fns = o.plan.fns.len();
    for (i, e) in entries.iter().enumerate() {
        let Some(e) = e else { continue };
        let t = all[i];
        let f = e.bits.iter().filter(|&&b| b < fns).count();
        let how = match e.how {
            How::Recorded => "recorded",
            How::Reused => "reused",
            How::Canary => "reused, canary equal",
        };
        let _ = writeln!(
            out,
            "{}\t{}\t{:.3}\t{}\t{f}\t{}\t{how}",
            suite.targets[usize::from(t.target)].name,
            suite.test(t).name,
            e.cpu,
            e.rss_kib,
            e.bits.len() - f
        );
    }
    std::fs::write(o.report, out).map_err(|e| format!("{}: {e}", o.report.display()))
}

/// Runs test `name` of `exe` alone, unmutated, recording its reach in a file beside `base` and,
/// with `trace` (the tree's spellings), what it read; its log is kept only when it fails.
fn run_one(
    env: &Env,
    exe: &Path,
    name: &str,
    threads: usize,
    base: &Path,
    trace: Option<&[PathBuf]>,
) -> Result<(Ran, Option<Reads>), String> {
    let reach = base.with_extension("reach");
    let log = base.with_extension("log");
    let traces = base.with_extension("trace");
    let mut c = match trace {
        Some(_) => {
            std::fs::create_dir_all(&traces).map_err(|e| format!("{}: {e}", traces.display()))?;
            let wrapper: Vec<OsString> = [
                "strace",
                "-ff",
                "-qq",
                "-y",
                "--seccomp-bpf",
                "-e",
                "trace=%file",
                "-e",
                "signal=none",
                "-o",
            ]
            .into_iter()
            .map(OsString::from)
            .chain([traces.join("t").into_os_string()])
            .collect();
            env.wrapped(&wrapper, exe, threads)
        }
        None => env.command(exe, threads),
    };
    c.args(["--exact", name]).env("WEIR_SCHEMA_REACH", &reach);
    let ran = env.run(c, &log, Duration::from_secs(3600))?;
    match ran.exit {
        Exit::Passed => {}
        Exit::Failed(Death::Cap) => {
            let cap = env.cap.as_deref().map_or("", |c: &Cap| &c.text);
            return Err(format!(
                "killed at the memory cap unmutated ({var}={cap}): raise {var} or set it to off; see {}",
                log.display(),
                var = exec::CAP_VAR,
            ));
        }
        Exit::Failed(_) => return Err(format!("failed; see {}", log.display())),
        Exit::TimedOut => return Err(format!("timed out; see {}", log.display())),
    }
    // A name `--exact` does not match passes having run nothing; then no mutant would run it.
    let out = std::fs::read_to_string(&log).unwrap_or_default();
    if !out.lines().any(|l| passed(l, name)) {
        return Err(format!(
            "`--exact {name}` ran no test; see {}",
            log.display()
        ));
    }
    let text = std::fs::read_to_string(&reach).unwrap_or_default();
    let bits: Vec<usize> = text.lines().filter_map(|l| l.parse().ok()).collect();
    let reads = trace.map(|trees| {
        let mut r = Reads::default();
        for e in std::fs::read_dir(&traces).into_iter().flatten().flatten() {
            match std::fs::read_to_string(e.path()) {
                Ok(t) => inputs::read_trace(&t, trees, &env.cwd, &mut r),
                Err(_) => r.opaque = true,
            }
        }
        r
    });
    let _ = std::fs::remove_file(&log);
    let _ = std::fs::remove_file(&reach);
    let _ = std::fs::remove_dir_all(&traces);
    Ok((
        Ran {
            cpu: ran.cpu,
            rss_kib: ran.rss_kib,
            bits,
        },
        reads,
    ))
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::schema;

    /// Held by each test that starts test processes: a record phase that meets a failure kills
    /// every live group of the process (`exec::kill_all`).
    pub static SPAWNING: Mutex<()> = Mutex::new(());

    #[test]
    fn a_canary_is_fixed_by_the_tree_and_skips_the_slow() {
        let reusable: Vec<usize> = (0..3000).collect();
        let cost = |i: usize| (format!("t::{i}"), if i % 7 == 0 { 120.0 } else { 1.0 });
        let a = canary(&reusable, 1, cost);
        assert_eq!(a.len(), 60, "2 percent");
        assert_eq!(a, canary(&reusable, 1, cost));
        assert_ne!(a, canary(&reusable, 2, cost), "another tree draws others");
        assert!(a.iter().all(|i| i % 7 != 0));
        assert_eq!(
            canary(&reusable[..30], 1, |i| (i.to_string(), 0.0)).len(),
            20
        );
        assert_eq!(canary(&reusable[..5], 1, |i| (i.to_string(), 0.0)).len(), 5);
    }

    /// Known long tests start first, longest first, then a heavy target's never measured ones,
    /// each on a worker of its own but one; the rest: a red test, the never measured, the
    /// cheapest.
    #[test]
    fn long_tests_start_first_on_their_own_workers() {
        // Test i: 0 failed last pass (and is long), 1 and 2 never measured (2 heavy), 3 a 1 s
        // test, 4 and 5 long, 6 a 0.5 s test.
        let cost = |i: usize| match i {
            0 => Some(500.0),
            1 | 2 => None,
            3 => Some(1.0),
            4 => Some(90.0),
            5 => Some(300.0),
            _ => Some(0.5),
        };
        let jobs: Vec<(usize, Job)> = (0..7).map(|i| (i, Job::Record)).collect();
        let q = order(&jobs, cost, |i| i == 0, |i| i == 2, 4);
        assert_eq!(
            q,
            Queues {
                long: vec![5, 4, 2],
                rest: vec![0, 1, 6, 3],
                long_workers: 3,
            }
        );
        assert_eq!(
            order(&jobs, cost, |i| i == 0, |i| i == 2, 2).long_workers,
            1
        );
        assert_eq!(order(&jobs, cost, |_| false, |_| false, 8).long_workers, 3);
        assert_eq!(
            order(&jobs, cost, |i| i == 0, |i| i == 2, 1).long_workers,
            0
        );
    }

    #[test]
    fn a_test_key_moves_with_any_input() {
        let dir = std::env::temp_dir().join(format!("weir-mutants-key-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("tests")).unwrap();
        std::fs::write(dir.join("tests/a.w"), "a").unwrap();
        let key = |g, c| {
            let mut s = States::new(&dir, Interner::default());
            let codes = [
                s.names.code(Use::List, "tests"),
                s.names.code(Use::Read, "tests/a.w"),
            ];
            test_key(g, c, Some(&codes), &mut s)
        };
        let k = key(1, 2);
        assert_eq!(k, key(1, 2));
        assert_ne!(k, key(3, 2), "the global key");
        assert_ne!(k, key(1, 3), "the compile key");
        std::fs::write(dir.join("tests/b.w"), "b").unwrap();
        assert_ne!(k, key(1, 2), "an added file in a listed directory");
        std::fs::remove_file(dir.join("tests/b.w")).unwrap();
        assert_eq!(k, key(1, 2));
        let whole = |states: &mut States| test_key(1, 2, None, states);
        let w = whole(&mut States::new(&dir, Interner::default()));
        std::fs::write(dir.join("src.rs"), "x").unwrap();
        assert_ne!(
            w,
            whole(&mut States::new(&dir, Interner::default())),
            "untraced, any file of the tree"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    const FX_LIB: &str = r#"pub fn cmp(a: u32, b: u32) -> bool {
    if a > 1 { a == b } else { false }
}

pub fn cached() -> u32 {
    static C: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *C.get_or_init(|| twice(21))
}

pub fn twice(x: u32) -> u32 {
    x * 2
}

pub struct P {
    pub x: u32,
    pub y: u32,
}

pub fn shapes(v: Option<u32>, n: u32) -> (u32, P, [u8; 2 + 1]) {
    let k = match v {
        Some(x) if x > n => x - n,
        Some(x) => {
            x + 1
        }
        None => 0,
    };
    let x = k;
    let p = P { x, ..P { x: 0, y: !n } };
    (k, p, [0; 2 + 1])
}

pub fn lazy(n: u32) -> impl Fn(u32) -> bool {
    let m = n % 3;
    move |x| x + m == n
}
"#;

    const FX_MAIN: &str = r#"fn main() {
    let a: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    print!("{}", fx::cmp(a, a));
}
"#;

    const FX_TESTS: &str = r#"#[test]
fn child() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_fx")).arg("2").output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "true");
}

#[test]
fn direct_cold() {
    assert!(!fx::cmp(0, 0));
}

#[test]
fn static_a() {
    assert_eq!(fx::cached(), 42);
}

#[test]
fn static_b() {
    assert_eq!(fx::cached() + 1, 43);
}

#[test]
fn shapes() {
    let (k, p, a) = fx::shapes(Some(5), 2);
    assert_eq!((k, p.x, p.y, a.len()), (3, 3, !2, 3));
}

#[test]
fn lazy() {
    assert!(fx::lazy(5)(3));
}
"#;

    /// A mutant of `FX_LIB`: `what` (in cargo-mutants' words) of the `nth` (from 0) `text` in
    /// it, which `len` bytes from there replace with `replacement`.
    fn fx_mutant(
        genre: &str,
        what: &str,
        text: &str,
        nth: usize,
        len: usize,
        replacement: &str,
    ) -> crate::list::Mutant {
        let at = FX_LIB.match_indices(text).nth(nth).unwrap().0;
        let pos = |b: usize| crate::list::Pos {
            line: FX_LIB[..b].matches('\n').count() + 1,
            col: FX_LIB[..b].rsplit('\n').next().unwrap().chars().count(),
        };
        let mut m = crate::list::tests::mutant(what, "", 1);
        m.name = format!("src/lib.rs:{}:{}: {what}", pos(at).line, pos(at).col + 1);
        m.file = "src/lib.rs".into();
        m.function = Some(what.rsplit(" in ").next().unwrap().into());
        m.span = crate::list::Span {
            start: pos(at),
            end: pos(at + len),
        };
        m.replacement = replacement.into();
        m.genre = genre.into();
        m
    }

    /// Planted: a site whose only killer evaluates it in a `weir`-like child process, and one
    /// evaluated once per process in a static's initialiser, are reached by the tests that
    /// observe them and caught; a test entering the function without evaluating the site is not
    /// selected; an `impl Trait` function's operators are arms of their expression; a second
    /// pass reuses every recording and its canary finds each as kept.
    #[test]
    fn planted_sites_through_a_child_and_a_static() {
        let _alone = SPAWNING.lock();
        use crate::list::Mutant;
        let root =
            std::env::temp_dir().join(format!("weir-mutants-planted-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let tree = root.join("tree");
        std::fs::create_dir_all(tree.join("src")).unwrap();
        std::fs::create_dir_all(tree.join("tests")).unwrap();
        std::fs::write(
            tree.join("Cargo.toml"),
            "[package]\nname = \"fx\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n",
        )
        .unwrap();
        std::fs::write(tree.join("src/lib.rs"), FX_LIB).unwrap();
        std::fs::write(tree.join("src/main.rs"), FX_MAIN).unwrap();
        std::fs::write(tree.join("tests/t.rs"), FX_TESTS).unwrap();
        let arm = FX_LIB.find("Some(x) if").unwrap();
        let arm_len = FX_LIB[arm..].find(',').unwrap() + 1;
        let arm_text = &FX_LIB[arm..arm + arm_len];
        let mutants: Vec<Mutant> = vec![
            fx_mutant(
                "BinaryOperator",
                "replace == with != in cmp",
                "==",
                0,
                2,
                "!=",
            ),
            fx_mutant(
                "BinaryOperator",
                "replace * with + in twice",
                "* 2",
                0,
                1,
                "+",
            ),
            fx_mutant(
                "MatchArmGuard",
                "replace match guard x > n with true in shapes",
                "x > n",
                0,
                5,
                "true",
            ),
            fx_mutant(
                "MatchArm",
                "delete match arm in shapes",
                arm_text,
                0,
                arm_len,
                "",
            ),
            fx_mutant(
                "StructField",
                "delete field x from struct P expression in shapes",
                "x, ..",
                0,
                3,
                "",
            ),
            fx_mutant("UnaryOperator", "delete ! in shapes", "!n", 0, 1, ""),
            fx_mutant("BinaryOperator", "replace % with / in lazy", "%", 0, 1, "/"),
            fx_mutant(
                "BinaryOperator",
                "replace == with != in lazy",
                "==",
                1,
                2,
                "!=",
            ),
        ];
        let plan = schema::plan(&tree, &mutants).unwrap();
        for g in schema::generate(&plan, &mutants) {
            let text = if g.path == "src/lib.rs" {
                format!("{}\npub mod {};\n", g.text, schema::RUNTIME_MODULE)
            } else {
                g.text
            };
            std::fs::write(tree.join(&g.path), text).unwrap();
        }
        std::fs::write(
            tree.join(format!("src/{}.rs", schema::RUNTIME_MODULE)),
            plan.runtime(),
        )
        .unwrap();
        let site = |m: usize| plan.reach(m).map(|r| plan.bit(r));
        assert!((0..mutants.len()).all(|m| matches!(plan.reach(m), Some(schema::Reach::Site(_)))));
        assert!(
            matches!(plan.route(6), schema::Route::Arm(_)),
            "an impl-Trait function's operator"
        );
        let built = match compile::build(
            &tree,
            &root.join("target"),
            compile::Profile::Debug,
            &["t"],
            &root.join("build.log"),
        )
        .unwrap()
        .0
        {
            compile::Outcome::Built(b) => b,
            compile::Outcome::Errors(e) => panic!(
                "{}",
                e.iter().map(|e| e.rendered.as_str()).collect::<String>()
            ),
        };
        let env = Env {
            vars: Vec::new(),
            cwd: tree.clone(),
            cache: cache_dir(&root).unwrap(),
            cap: None,
        };
        let report = root.join("record.tsv");
        let mut files = Vec::new();
        crate::inputs::walk(&tree, &tree, &mut files);
        let copied = (files.into_iter())
            .map(|f| (f.clone(), crate::inputs::content(&tree.join(f)).unwrap()))
            .collect();
        let sources = Sources::new(&tree, &copied, &built.exes);
        let o = Options {
            root: &root,
            tree: &tree,
            sources: &sources,
            plan: &plan,
            workers: 2,
            threads: 1,
            scratch: &root,
            report: &report,
            fresh: false,
            known: &HashMap::new(),
        };
        let suite = record(&env, &built, &o).unwrap();
        let names = |v: Vec<TestRef>| {
            v.into_iter()
                .map(|t| suite.test(t).name.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(suite.select(site(0))), ["child"]);
        let cmp = plan.bit(schema::Reach::Fn(plan.owner[0].map(schema::fid).unwrap()));
        assert_eq!(names(suite.select(Some(cmp))), ["child", "direct_cold"]);
        assert_eq!(names(suite.select(site(1))), ["static_a", "static_b"]);
        for (m, mu) in mutants.iter().enumerate().take(6).skip(2) {
            assert_eq!(names(suite.select(site(m))), ["shapes"], "{}", mu.name);
        }
        let killers = Mutex::new(std::collections::BTreeMap::new());
        let ctx = crate::run::Ctx {
            suite: &suite,
            env: &env,
            threads: 1,
            profile: compile::Profile::Debug,
            killers: &killers,
            early: &Mutex::new(BTreeSet::new()),
            logs: root.clone(),
        };
        for (m, killer) in [
            (0, "t::child"),
            (1, "t::static_a"),
            (4, "t::shapes"),
            (6, "t::lazy"),
            (7, "t::lazy"),
        ] {
            let tested = crate::run::test(
                &ctx,
                &built.exes,
                Some(schema::mutant_id(m)),
                &[&m.to_string()],
                &suite.select(site(m)),
                "planted",
            )
            .unwrap();
            match tested.outcome {
                crate::out::Outcome::Caught {
                    killer: Some(k), ..
                } => assert_eq!(k, killer),
                _ => panic!("{} not caught", mutants[m].name),
            }
        }
        let again = record(&env, &built, &o).unwrap();
        assert_eq!(names(again.select(site(0))), ["child"]);
        let tsv = std::fs::read_to_string(&report).unwrap();
        assert_eq!(
            tsv.lines()
                .filter(|l| l.ends_with("\treused, canary equal"))
                .count(),
            6,
            "{tsv}"
        );
        // A kept recording made stale by hand: the canary refuses the pass, naming it.
        let path = root.join(STORE);
        let mut kept = Store::load(&path).unwrap();
        kept.tests
            .get_mut(&("t".into(), "child".into()))
            .unwrap()
            .reach
            .clear();
        kept.save(&path).unwrap();
        let Err(e) = record(&env, &built, &o) else {
            panic!("a stale recording passed the canary");
        };
        assert!(
            e.contains("t::child: kept nothing it no longer reaches, reaches fn src/lib.rs"),
            "{e}"
        );
        std::fs::remove_dir_all(&root).unwrap();
    }
}
