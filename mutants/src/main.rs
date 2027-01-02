//! weir-mutants: mutation testing of weir by mutant schemata.
//!
//! cargo-mutants lists the mutants (its operators, and `.cargo/mutants.toml`'s scope and
//! exclusions); every mutated function in a scratch copy of the tree becomes a `match` on the
//! running mutant; one `gate` build holds them all. The unmutated build then runs each test alone
//! and records which mutated functions, and which mutated expressions in them, it reaches; each
//! mutant runs only the tests that reached what it changes, with `WEIR_SCHEMA_MUTANT` naming it.
//! A function the rewrite cannot hold (`const fn`, one inside another mutated function) has its
//! mutants built one at a time, several at once, each in a tree of its own, and one returning
//! `impl Trait` all but its operator and guard mutants, which become arms of their expression.
//! Output: `mutants.out/` as cargo-mutants writes it (docs/commands.md `mutants-diff`); the build
//! and its tree stay for `--only-test` (`prove`).

mod branch;
mod compile;
mod exclude;
mod exec;
mod inputs;
mod list;
mod out;
mod prove;
mod run;
mod schema;
mod sources;
mod standalone;
mod store;
mod suite;

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use serde_json::json;

use crate::list::Mutant;
use crate::out::{Counts, Judged, Outcome, Writer};
use crate::schema::{Plan, Route};
use crate::suite::{Env, TestRef};

const USAGE: &str = "\
usage: weir-mutants [--since <rev>] [--re <regex>]… [--iterate] [-j <n>] [--all-tests]
                    [--no-defer] [--rerecord] [--keep]
                    [--list | --exclusions | --only-test <test>…]

  --since <rev>     only mutants the tree at <rev> did not have, or excluded: a mutant is what
                    it replaces in its function and the line it is on, so moved code has none;
                    the tests the diff since <rev> adds or edits run first for every mutant
  --re <regex>      only mutants whose name matches (cargo-mutants' --re), repeatable
  --iterate         skip what the last pass caught or found unviable, carrying it into this
                    pass's lists: a stopped pass loses only the mutants in flight; its missed,
                    timed-out and deferred mutants run again
  -j <n>            mutants tested at once (default: a quarter of the cores); each test
                    process gets cores / n threads; up to n standalone builds at once
  --all-tests       run every test for every mutant, not only those reaching what it changes
  --no-defer        judge every mutant: by default, once a mutant survives its tests, the
                    later mutants of its function are deferred (not run, listed in
                    deferred.txt, run by --iterate), since the test owed likely kills them too
  --list            print each mutant and how it would be tested, then exit; an entry of
                    mutants/exclude.toml that excludes none is named on stderr, where a pass
                    refuses
  --exclusions      check that every entry of mutants/exclude.toml excludes a mutant, then exit
  --only-test <target::name>
                    repeatable, with --re: run only these tests under only those mutants,
                    on the last pass's build when the sources it compiled are unchanged
                    (else rebuilt, said first), without recording; a named test whose kept
                    recording does not reach a mutant does not run under it; prints per
                    mutant the test that caught it; writes nothing to mutants.out
  --rerecord        record every test's reach again instead of reusing what is kept
  --keep            keep the scratch trees

A kept recording is keyed by the whole tree: any change to the checkout records every test
again. WEIR_MUTANTS_TRACE=on traces what each test reads (strace -f; about a tenth more
recording CPU) and keys it by that, so a recording outlives a change it did not read. The
record line says which: (untraced: keyed by the whole tree; …) or (their reads traced).";

struct Options {
    since: Option<String>,
    filters: Vec<String>,
    iterate: bool,
    jobs: Option<NonZeroUsize>,
    selection: Selection,
    defer: bool,
    mode: Mode,
    keep: bool,
    rerecord: bool,
}

#[derive(PartialEq, Eq)]
enum Mode {
    Test,
    /// `--list`.
    List,
    /// `--exclusions`.
    Exclusions,
    /// `--only-test`.
    Prove(Vec<prove::Label>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selection {
    /// The tests the unmutated run saw reach the mutant's function.
    Reaching,
    /// Every test: the reference the selection is checked against.
    All,
}

fn options() -> Result<Options, String> {
    let mut o = Options {
        since: None,
        filters: Vec::new(),
        iterate: false,
        jobs: None,
        selection: Selection::Reaching,
        defer: true,
        mode: Mode::Test,
        keep: false,
        rerecord: false,
    };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || {
            args.next()
                .ok_or_else(|| format!("{a} takes a value\n{USAGE}"))
        };
        match a.as_str() {
            "--since" => o.since = Some(value()?),
            "--re" | "-F" => o.filters.push(value()?),
            "--iterate" => o.iterate = true,
            "-j" | "--jobs" => {
                let v = value()?;
                o.jobs = Some(
                    v.parse()
                        .map_err(|_| format!("-j {v}: not a positive count"))?,
                );
            }
            "--all-tests" => o.selection = Selection::All,
            "--no-defer" => o.defer = false,
            "--list" => o.mode = Mode::List,
            "--exclusions" => o.mode = Mode::Exclusions,
            "--only-test" => {
                let label = prove::Label::parse(&value()?)?;
                match &mut o.mode {
                    Mode::Prove(tests) => tests.push(label),
                    m => *m = Mode::Prove(vec![label]),
                }
            }
            "--keep" => o.keep = true,
            "--rerecord" => o.rerecord = true,
            "-h" | "--help" => return Err(USAGE.into()),
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    if matches!(o.mode, Mode::Prove(_)) && o.filters.is_empty() {
        return Err(format!(
            "--only-test needs --re naming the mutants\n{USAGE}"
        ));
    }
    Ok(o)
}

fn main() -> ExitCode {
    // Before any thread starts, so every thread inherits the blocked stop signals.
    exec::handle_interrupts();
    match pass() {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("weir-mutants: {e}");
            ExitCode::from(1)
        }
    }
}

/// Exit codes as cargo-mutants': 0 every mutant caught or unviable, 2 some missed, 3 none missed
/// but some timed out, 4 a test fails unmutated, 1 anything else.
fn pass() -> Result<u8, String> {
    let o = options()?;
    let root = std::env::current_dir().map_err(|e| e.to_string())?;
    if !root.join(".cargo/mutants.toml").is_file() {
        return Err("run from the root of the weir tree (no .cargo/mutants.toml here)".into());
    }
    let cores = std::thread::available_parallelism().map_or(1, NonZeroUsize::get);
    let jobs = o.jobs.map_or((cores / 4).max(1), NonZeroUsize::get);
    let threads = (cores / jobs).max(1);
    let scratch = std::env::temp_dir().join(format!("weir-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    if !o.keep {
        exec::clear_when_stopped(&scratch);
    }
    let result = run_pass(&o, &root, &scratch, cores, jobs, threads);
    if o.keep {
        eprintln!("weir-mutants: scratch trees kept in {}", scratch.display());
    } else {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    result
}

fn run_pass(
    o: &Options,
    root: &Path,
    scratch: &Path,
    cores: usize,
    jobs: usize,
    threads: usize,
) -> Result<u8, String> {
    let t0 = Instant::now();
    let select = list::Only {
        since: o.since.as_deref(),
        filters: &o.filters,
    };
    if let Mode::Prove(tests) = &o.mode {
        let rebuild = || -> Result<prove::Kept, String> {
            let mutants = list::list(root, scratch, &select)?;
            let mut plan = schema::plan(root, &mutants)?;
            Ok(schema_build(root, scratch, &mut plan, &mutants)?.1)
        };
        let p = prove::Proof {
            root,
            scratch,
            filters: &o.filters,
            tests,
            jobs,
            threads,
        };
        return prove::prove(&p, rebuild);
    }
    // A list is of help where an exclusion has died, to see what it should name now; only a
    // pass, whose results the entry would skew, is refused.
    let mut mutants = match o.mode {
        Mode::List => {
            let (mutants, dead) = list::list_with_dead(root, scratch, &select)?;
            if let Some(dead) = dead {
                eprintln!("weir-mutants: {dead}");
            }
            mutants
        }
        _ => list::list(root, scratch, &select)?,
    };
    if o.mode == Mode::Exclusions {
        println!(
            "weir-mutants: every entry of {} excludes a mutant",
            exclude::FILE
        );
        return Ok(0);
    }
    let previous = out::previous(root);
    let mut carried = Vec::new();
    if o.iterate {
        mutants.retain(|m| {
            let key = m.key.to_string();
            let caught = previous.caught.contains(&key);
            let done = caught || previous.unviable.contains(&key);
            if done {
                carried.push((m.name.clone(), key, caught));
            }
            !done
        });
    }
    let mut plan = schema::plan(root, &mutants)?;
    if o.mode == Mode::List {
        for (m, mu) in mutants.iter().enumerate() {
            match plan.route(m) {
                Route::Arm(f) => println!("{}\tschema fn {f}", mu.name),
                Route::Standalone { why, .. } => println!("{}\tstandalone: {why}", mu.name),
                Route::Unviable(why) => println!("{}\tunviable: {why}", mu.name),
            }
        }
        return Ok(0);
    }
    if mutants.is_empty() {
        println!("weir-mutants: no mutants to test");
        return Ok(0);
    }
    let cap = exec::Cap::from_env()?.map(Arc::new);
    let writer = Writer::start(root, mutants.len())?;
    for (name, key, caught) in &carried {
        writer.carry(name, key, *caught);
    }
    println!(
        "weir-mutants: {} mutants ({} carried over), {jobs} at once, {threads} threads each",
        mutants.len(),
        carried.len()
    );
    let listed = t0.elapsed().as_secs_f64();

    let t1 = Instant::now();
    let (built, kept) = schema_build(root, scratch, &mut plan, &mutants)?;
    let tree = &kept.tree;
    let build_secs = t1.elapsed().as_secs_f64();

    let env = Env {
        vars: suite::config_env(tree)?,
        cwd: tree.clone(),
        cache: suite::cache_dir(scratch)?,
        cap: cap.clone(),
    };
    let t2 = Instant::now();
    let report = root.join(out::DIR).join("record.tsv");
    let suite = match suite::record(
        &env,
        &built,
        &suite::Options {
            root,
            tree,
            sources: &kept.sources,
            plan: &plan,
            workers: cores_for_record(jobs * threads),
            threads: suite::RECORD_THREADS,
            scratch,
            report: &report,
            fresh: o.rerecord,
            known: &previous.costs,
        },
    ) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("weir-mutants: {e}");
            return Ok(4);
        }
    };
    let record_secs = t2.elapsed().as_secs_f64();
    let reached = (0..plan.fns.len())
        .filter(|&f| !suite.reaching(f).is_empty())
        .count();
    println!(
        "weir-mutants: built in {build_secs:.0}s; {} tests recorded in {record_secs:.0}s; {reached} of {} mutated functions reached",
        suite.all().len(),
        plan.fns.len()
    );

    let killers = Mutex::new(previous.killers);
    let early = Mutex::new(match &o.since {
        Some(rev) => branch_tests(&suite, &branch::touched(root, rev)?),
        None => BTreeSet::new(),
    });
    println!(
        "weir-mutants: {} tests the diff adds or edits run first",
        early.lock().unwrap_or_else(|p| p.into_inner()).len()
    );
    let ctx = run::Ctx {
        suite: &suite,
        env: &env,
        threads,
        profile: compile::Profile::Gate,
        killers: &killers,
        early: &early,
        logs: writer.log_dir(),
    };
    let all = suite.all();
    let select = |m: usize| -> Vec<TestRef> {
        match o.selection {
            Selection::Reaching => suite.select(plan.reach(m).map(|r| plan.bit(r))),
            Selection::All => all.clone(),
        }
    };

    let mut arms: BTreeMap<schema::Fid, Vec<usize>> = BTreeMap::new();
    let mut standalone = Vec::new();
    for (m, mu) in mutants.iter().enumerate() {
        match plan.route(m) {
            Route::Arm(f) => arms.entry(f).or_default().push(m),
            Route::Standalone { .. } => standalone.push(m),
            Route::Unviable(why) => writer.judge(Judged {
                name: mu.name.clone(),
                key: mu.key.to_string(),
                outcome: Outcome::Unviable { why },
                route: "schema",
                tests: 0,
                secs: 0.0,
                cpu: 0.0,
                rerun: false,
            }),
        }
    }
    // One mutant of each function, then a second of each, …: a function's later mutants start
    // after its earlier ones have named their killers, or survived.
    let mut queue = Vec::new();
    for round in 0.. {
        let before = queue.len();
        queue.extend(arms.values().filter_map(|ms| ms.get(round).copied()));
        if queue.len() == before {
            break;
        }
    }
    let deferral = Deferral::new(o.defer);
    let work = Work {
        ctx: &ctx,
        plan: &plan,
        mutants: &mutants,
        exes: &built.exes,
        select: &select,
        writer: &writer,
        deferral: &deferral,
        rerun: false,
    };

    let t3 = Instant::now();
    run_mutants(&work, root, scratch, &queue, &standalone, jobs)?;
    let rerun = rerun_timeouts(&writer, jobs, |names, rjobs| {
        let ctx = run::Ctx {
            threads: (cores / rjobs).max(1),
            logs: ctx.logs.clone(),
            ..ctx
        };
        let queue: Vec<usize> = (queue.iter().copied())
            .filter(|&m| names.contains(&mutants[m].name))
            .collect();
        let standalone: Vec<usize> = (standalone.iter().copied())
            .filter(|&m| names.contains(&mutants[m].name))
            .collect();
        let work = Work {
            ctx: &ctx,
            rerun: true,
            ..work
        };
        run_mutants(&work, root, scratch, &queue, &standalone, rjobs)
    })?;
    let test_secs = t3.elapsed().as_secs_f64();
    let killers = killers.into_inner().unwrap_or_else(|p| p.into_inner());
    let phases = json!({
        "list_secs": listed.round(),
        "build_secs": build_secs.round(),
        "record_secs": record_secs.round(),
        "test_secs": test_secs.round(),
        "jobs": jobs,
        "threads": threads,
        "tests": all.len(),
        "functions": plan.fns.len(),
        "functions_reached": reached,
        // The unmutated recording's CPU seconds per target, kept or recorded: what a pass with
        // nothing kept pays before any mutant.
        "record_cpu_secs": (suite.targets.iter())
            .map(|t| (t.name, t.tests.iter().map(|x| x.cpu).sum::<f64>().round()))
            .collect::<BTreeMap<_, _>>(),
        // What this pass's recording ran per target: processes and CPU seconds.
        "record_ran": (suite.targets.iter())
            .map(|t| (t.name, json!([t.spent.0, t.spent.1.round()])))
            .collect::<BTreeMap<_, _>>(),
        "record_traced": suite.traced,
        // Per target: its candidates of its tests (`compile::Cases`).
        "candidates": (suite.targets.iter())
            .map(|t| (t.name, json!([t.tests.len(), t.listed])))
            .collect::<BTreeMap<_, _>>(),
    });
    let counts = writer.finish(&killers, phases)?;
    if let Some(cap) = &cap {
        cap.finish();
    }
    // On stderr and before the summary, which stays stdout's last line for `tail`.
    if counts.missed > 0 {
        let outside: Vec<String> = (["std", "por", "native"].iter())
            .filter(|t| !built.targets.contains(t))
            .map(|t| format!("tests/{t}.rs"))
            .collect();
        eprintln!(
            "weir-mutants: the pass ran only {}: a test in another binary ({}) kills nothing here, and a survivor says nothing about what those observe (docs/debugging.md \"Unpinned behaviour\")",
            built.targets.join(", "),
            outside.join(", ")
        );
    }
    let (line, status) = summary(
        mutants.len(),
        t0.elapsed().as_secs_f64(),
        counts,
        rerun.as_ref(),
    );
    println!("{line}");
    Ok(status)
}

/// The tests of `suite` a change of `touched` names.
fn branch_tests(suite: &suite::Suite, touched: &[branch::Touch]) -> BTreeSet<TestRef> {
    (suite.all().into_iter())
        .filter(|&t| {
            let label = suite.label(t);
            let (target, name) = label.split_once("::").expect("a label is target::name");
            touched.iter().any(|x| x.names(target, name))
        })
        .collect()
}

/// Whether a function's later mutants wait for `--iterate` once one of them survived.
struct Deferral {
    on: bool,
    /// Per (file, function), the first of its mutants that survived.
    survivors: Mutex<BTreeMap<(String, String), String>>,
}

impl Deferral {
    fn new(on: bool) -> Deferral {
        Deferral {
            on,
            survivors: Mutex::new(BTreeMap::new()),
        }
    }

    /// Mutant `name` of `function` in `file` as `test` judges it (outcome, tests run, CPU-s),
    /// or deferred, untested, when an earlier mutant of its function survived.
    fn judge(
        &self,
        (file, function): (&str, Option<&str>),
        name: &str,
        test: impl FnOnce() -> Result<(Outcome, usize, f64), String>,
    ) -> Result<(Outcome, usize, f64), String> {
        let Some(function) = function else {
            return test();
        };
        let key = (file.to_string(), function.to_string());
        let survivor = (self.survivors.lock().unwrap_or_else(|p| p.into_inner()))
            .get(&key)
            .filter(|_| self.on)
            .cloned();
        if let Some(survivor) = survivor {
            return Ok((Outcome::Deferred { survivor }, 0, 0.0));
        }
        let judged = test()?;
        if judged.0.survived() {
            let mut survivors = self.survivors.lock().unwrap_or_else(|p| p.into_inner());
            survivors.entry(key).or_insert_with(|| name.to_string());
        }
        Ok(judged)
    }
}

/// The timeouts of a pass, rerun once with a quarter of its jobs (at least one): a pass's own
/// load slows each mutant's tests past a timeout that does not scale with it (decision 9910).
struct Rerun {
    jobs: usize,
    count: usize,
    caught: usize,
}

/// Reruns, through `run(names, jobs)`, every mutant `writer` judged a timeout; `None` if none was.
fn rerun_timeouts(
    writer: &Writer,
    jobs: usize,
    run: impl FnOnce(&BTreeSet<String>, usize) -> Result<(), String>,
) -> Result<Option<Rerun>, String> {
    let names = writer.timed_out();
    if names.is_empty() {
        return Ok(None);
    }
    let rjobs = (jobs / 4).max(1);
    println!(
        "weir-mutants: rerunning {} timeouts, {rjobs} at once",
        names.len()
    );
    run(&names, rjobs)?;
    Ok(Some(Rerun {
        jobs: rjobs,
        count: names.len(),
        caught: writer.caught_of(&names),
    }))
}

/// The summary line and the exit status, cargo-mutants': 2 some missed, 3 none missed but some
/// timed out, else 0. A deferred mutant waits on a survivor, so it never stands alone.
fn summary(total: usize, secs: f64, c: Counts, rerun: Option<&Rerun>) -> (String, u8) {
    let on_sample = match c.sampled {
        0 => String::new(),
        n => format!(" ({n} on a sample)"),
    };
    let mut line = format!(
        "weir-mutants: {total} mutants in {secs:.0}s: {} missed{on_sample}, {} caught, {} unviable, {} timeouts",
        c.missed, c.caught, c.unviable, c.timeout
    );
    if c.deferred > 0 {
        line += &format!(", {} deferred", c.deferred);
    }
    if let Some(r) = rerun {
        line += &format!(
            " ({} timeouts rerun {} at once, {} of them caught)",
            r.count, r.jobs, r.caught
        );
    }
    let status = if c.missed > 0 {
        2
    } else if c.timeout > 0 {
        3
    } else {
        0
    };
    (line, status)
}

/// What testing a pass's mutants reads.
#[derive(Clone, Copy)]
struct Work<'a> {
    ctx: &'a run::Ctx<'a>,
    plan: &'a Plan,
    mutants: &'a [Mutant],
    /// The schema build's test executables.
    exes: &'a [PathBuf],
    select: &'a (dyn Fn(usize) -> Vec<TestRef> + Sync),
    writer: &'a Writer,
    deferral: &'a Deferral,
    /// Each judgment is a timeout's rerun.
    rerun: bool,
}

impl Work<'_> {
    /// Judges mutant `m` as `test` finds it, unless a survivor of its function defers it.
    fn judge(
        &self,
        m: usize,
        route: &'static str,
        test: impl FnOnce() -> Result<(Outcome, usize, f64), String>,
    ) -> Result<(), String> {
        let mu = &self.mutants[m];
        let start = Instant::now();
        let at = (mu.file.as_str(), mu.function.as_deref());
        let (outcome, tests, cpu) = self.deferral.judge(at, &mu.name, test)?;
        self.writer.judge(Judged {
            name: mu.name.clone(),
            key: mu.key.to_string(),
            outcome,
            route,
            tests,
            secs: start.elapsed().as_secs_f64(),
            cpu,
            rerun: self.rerun,
        });
        Ok(())
    }

    fn tag(&self, m: usize) -> String {
        if self.rerun {
            format!("{m}.rerun")
        } else {
            m.to_string()
        }
    }
}

/// Tests the schema arms `queue` and the mutants `standalone` on `jobs` workers; the first few,
/// as many as `standalone::slots` allows, each build standalone mutants in a tree of their own
/// until none is left, then join the others on the arms.
fn run_mutants(
    work: &Work,
    root: &Path,
    scratch: &Path,
    queue: &[usize],
    standalone: &[usize],
    jobs: usize,
) -> Result<(), String> {
    let slots = standalone::slots(scratch, jobs, standalone.len())?;
    if slots > 0 {
        println!(
            "weir-mutants: {} standalone mutants, {slots} built at once ({})",
            standalone.len(),
            standalone::PROFILE.name()
        );
    }
    let (next, next_standalone) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let failure: Mutex<Option<String>> = Mutex::new(None);
    let fail = |e: String| {
        failure
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .get_or_insert(e);
    };
    std::thread::scope(|s| {
        for w in 0..jobs {
            let (next, next_standalone, fail) = (&next, &next_standalone, &fail);
            s.spawn(move || {
                if w < slots {
                    let r = standalone::run(work, root, scratch, w, standalone, next_standalone);
                    if let Err(e) = r {
                        return fail(e);
                    }
                }
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&m) = queue.get(i) else { break };
                    let Route::Arm(_) = work.plan.route(m) else {
                        unreachable!("queued arm")
                    };
                    let r = work.judge(m, "schema", || {
                        let t = run::test(
                            work.ctx,
                            work.exes,
                            Some(schema::mutant_id(m)),
                            &[&work.mutants[m].site_key(), work.mutants[m].fn_key()],
                            &(work.select)(m),
                            &work.tag(m),
                        )?;
                        Ok((t.outcome, t.tests, t.cpu))
                    });
                    if let Err(e) = r {
                        return fail(e);
                    }
                }
            });
        }
    });
    match failure.into_inner().unwrap_or_else(|p| p.into_inner()) {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Recording runs one test per process; most use one thread, a few spread over four.
fn cores_for_record(cores: usize) -> usize {
    (cores / 2).max(1)
}

/// Writes the schema into `tree` and builds it, rejecting each arm rustc rejects and demoting
/// each function whose rewrite itself fails, until it builds.
fn build_schema(
    root: &Path,
    tree: &Path,
    scratch: &Path,
    plan: &mut Plan,
    mutants: &[Mutant],
) -> Result<compile::Built, String> {
    let target_dir = root.join(prove::BUILD_DIR);
    let targets = compile::targets(mutants);
    for round in 1.. {
        let generated = write_schema(root, tree, plan, mutants)?;
        let log = scratch.join(format!("build-{round}.log"));
        match compile::build(tree, &target_dir, compile::Profile::Gate, &targets, &log)?.0 {
            compile::Outcome::Built(b) => return Ok(b),
            compile::Outcome::Errors(errors) => {
                let changed = plan.blame(&generated, &errors)?;
                let rejected = plan.rejected.iter().filter(|r| r.is_some()).count();
                let dropped = plan.sites.iter().filter(|s| s.dropped.is_some()).count();
                eprintln!(
                    "weir-mutants: build {round}: {changed} arms, probes or functions set aside ({rejected} arms unviable, {dropped} probes dropped so far)"
                );
            }
        }
    }
    unreachable!()
}

/// Writes every mutated file of `plan` into `tree`, rewritten where a function is, and the runtime
/// module, each only where its text changed (so cargo rebuilds nothing a kept build has); returns
/// the rewritten files.
fn write_schema(
    root: &Path,
    tree: &Path,
    plan: &Plan,
    mutants: &[Mutant],
) -> Result<Vec<schema::Generated>, String> {
    let generated = schema::generate(plan, mutants);
    let mut texts: BTreeMap<&str, &str> = (plan.files.iter())
        .map(|f| (f.path.as_str(), f.text.as_str()))
        .collect();
    texts.extend(generated.iter().map(|g| (g.path.as_str(), g.text.as_str())));
    let lib_text = match texts.get("src/lib.rs") {
        Some(t) => t.to_string(),
        None => std::fs::read_to_string(root.join("src/lib.rs")).map_err(|e| e.to_string())?,
    };
    let module = schema::RUNTIME_MODULE;
    let lib = format!("{lib_text}\n#[doc(hidden)]\npub mod {module};\n");
    let runtime_path = format!("src/{module}.rs");
    let runtime = plan.runtime();
    texts.insert("src/lib.rs", &lib);
    texts.insert(&runtime_path, &runtime);
    for (rel, text) in texts {
        let path = tree.join(rel);
        if std::fs::read(&path).is_ok_and(|b| b == text.as_bytes()) {
            continue;
        }
        // `sync_tree` leaves the files written here alone, so a directory holding only mutated
        // files (a new module's, `src/check/facts/`) exists in the tree only once this makes it.
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        std::fs::write(&path, text).map_err(|e| format!("{rel}: {e}"))?;
    }
    Ok(generated)
}

/// Brings `prove::BUILD_DIR/tree`, kept beside the build for `--only-test`, to the checkout,
/// writes the schema into it and builds it; records the build in `pass.json` there. A kept build
/// of the same plan (`Plan::key`) lends it what its builds set aside, and cargo rebuilds only what
/// a changed file reaches: a file is written only where its text changed.
fn schema_build(
    root: &Path,
    scratch: &Path,
    plan: &mut Plan,
    mutants: &[Mutant],
) -> Result<(compile::Built, prove::Kept), String> {
    let dir = root.join(prove::BUILD_DIR);
    let tree = dir.join("tree");
    let key = plan.key(mutants);
    if let Ok(k) = prove::Kept::load(root)
        && k.set_aside.key == key
    {
        plan.restore(&k.set_aside);
    }
    let _ = std::fs::remove_file(dir.join("pass.json"));
    let mut rewritten: BTreeSet<String> = plan.files.iter().map(|f| f.path.clone()).collect();
    rewritten.insert("src/lib.rs".into());
    rewritten.insert(format!("src/{}.rs", schema::RUNTIME_MODULE));
    let copied = sync_tree(root, &tree, &rewritten)?;
    let built = build_schema(root, &tree, scratch, plan, mutants)?;
    let routes = (mutants.iter().enumerate())
        .map(|(m, mu)| prove::Mutant {
            name: mu.name.clone(),
            reach: plan.reach(m).and_then(|r| plan.identity(plan.bit(r))),
            route: match plan.route(m) {
                Route::Arm(_) => prove::Route::Arm(schema::mutant_id(m)),
                Route::Standalone { .. } => prove::Route::Standalone {
                    file: plan.files[plan.file_of[m]].path.clone(),
                    at: plan.at[m],
                    replacement: mu.replacement.clone(),
                },
                Route::Unviable(_) => prove::Route::Unviable,
            },
        })
        .collect();
    let sources = sources::Sources::new(&tree, &copied, &built.exes);
    let exes = (built.targets.iter().zip(&built.exes))
        .map(|(t, e)| (t.to_string(), e.clone()))
        .collect();
    let kept = prove::Kept {
        tree,
        exes,
        sources,
        rewritten,
        mutants: routes,
        set_aside: plan.set_aside(key),
    };
    kept.save(root)?;
    Ok((built, kept))
}

/// Makes `to` hold the files git tracks or would track (not ignored) in `root`, never a
/// `node_modules` directory, which is no input of the build: each written only where its text
/// differs, so an unchanged file keeps the time cargo built it at; every other file and empty
/// directory of `to` removed, but those of `keep`, which are neither written nor removed.
/// Returns each file's key as `root` has it (`inputs::content`), those of `keep` included.
fn sync_tree(
    root: &Path,
    to: &Path,
    keep: &BTreeSet<String>,
) -> Result<BTreeMap<String, u128>, String> {
    let out = Command::new("git")
        .current_dir(root)
        .args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
        ])
        .output()
        .map_err(|e| format!("git ls-files: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git ls-files: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let mut files = BTreeMap::new();
    let mut links = BTreeSet::new();
    for rel in out.stdout.split(|&b| b == 0).filter(|p| !p.is_empty()) {
        let rel = std::str::from_utf8(rel).map_err(|e| e.to_string())?;
        if Path::new(rel)
            .components()
            .any(|c| c.as_os_str() == "node_modules")
        {
            continue;
        }
        let from = root.join(rel);
        let Ok(meta) = std::fs::symlink_metadata(&from) else {
            // Tracked but deleted in the working tree.
            continue;
        };
        let dest = to.join(rel);
        if meta.file_type().is_symlink() {
            let target = std::fs::read_link(&from).map_err(|e| e.to_string())?;
            links.insert(rel.to_string());
            if keep.contains(rel) || std::fs::read_link(&dest).is_ok_and(|t| t == target) {
                continue;
            }
            if let Some(dir) = dest.parent() {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            let _ = std::fs::remove_file(&dest);
            std::os::unix::fs::symlink(target, &dest)
                .map_err(|e| format!("{}: {e}", dest.display()))?;
        } else if meta.is_file() {
            let bytes = std::fs::read(&from).map_err(|e| format!("{}: {e}", from.display()))?;
            files.insert(rel.to_string(), inputs::content_of(&bytes));
            if keep.contains(rel)
                || (std::fs::symlink_metadata(&dest).is_ok_and(|m| m.is_file())
                    && std::fs::read(&dest).is_ok_and(|b| b == bytes))
            {
                continue;
            }
            if let Some(dir) = dest.parent() {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            let _ = std::fs::remove_file(&dest);
            std::fs::write(&dest, &bytes).map_err(|e| format!("{}: {e}", dest.display()))?;
            if meta.permissions().mode() & 0o111 != 0 {
                std::fs::set_permissions(&dest, meta.permissions())
                    .map_err(|e| format!("{}: {e}", dest.display()))?;
            }
        }
    }
    let mut present = Vec::new();
    inputs::walk(to, to, &mut present);
    for rel in present {
        if !files.contains_key(&rel) && !links.contains(&rel) && !keep.contains(&rel) {
            let _ = std::fs::remove_file(to.join(&rel));
        }
    }
    remove_empty_dirs(to);
    Ok(files)
}

/// Removes every empty directory under `dir` (not `dir`), deepest first; whether `dir` is empty.
fn remove_empty_dirs(dir: &Path) -> bool {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return false;
    };
    let mut empty = true;
    for e in rd.flatten() {
        let p = e.path();
        let is_dir = e.file_type().is_ok_and(|t| t.is_dir());
        if !(is_dir && remove_empty_dirs(&p) && std::fs::remove_dir(&p).is_ok()) {
            empty = false;
        }
    }
    empty
}

#[cfg(test)]
mod tests {
    use super::*;

    fn judged(name: &str, outcome: Outcome, rerun: bool) -> Judged {
        Judged {
            name: name.into(),
            key: name.into(),
            outcome,
            route: "schema",
            tests: 1,
            secs: 0.0,
            cpu: 0.0,
            rerun,
        }
    }

    /// A pass of 8 jobs whose mutant `a` timed out and `b` was caught; its rerun judges `a` as
    /// `again`. Returns the summary line, the exit status and `mutants.out`'s lists.
    fn pass(test: &str, again: Outcome) -> (String, u8, BTreeMap<&'static str, String>) {
        let root = std::env::temp_dir().join(format!("weir-mutants-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let writer = Writer::start(&root, 2).unwrap();
        writer.judge(judged("a", Outcome::Timeout, false));
        writer.judge(judged(
            "b",
            Outcome::Caught {
                killer: None,
                how: None,
            },
            false,
        ));
        let rerun = rerun_timeouts(&writer, 8, |names, jobs| {
            assert_eq!(names.iter().collect::<Vec<_>>(), ["a"]);
            assert_eq!(jobs, 2);
            writer.judge(judged("a", again, true));
            Ok(())
        })
        .unwrap();
        let counts = writer.finish(&BTreeMap::new(), json!({})).unwrap();
        let (line, status) = summary(2, 0.0, counts, rerun.as_ref());
        let lists = ["caught.txt", "timeout.txt", "rerun.txt"]
            .map(|f| {
                (
                    f,
                    std::fs::read_to_string(root.join(out::DIR).join(f)).unwrap(),
                )
            })
            .into();
        std::fs::remove_dir_all(&root).unwrap();
        (line, status, lists)
    }

    #[test]
    fn rerun_catches_a_timeout() {
        let (line, status, lists) = pass(
            "caught",
            Outcome::Caught {
                killer: None,
                how: None,
            },
        );
        assert_eq!(
            line,
            "weir-mutants: 2 mutants in 0s: 0 missed, 2 caught, 0 unviable, 0 timeouts (1 timeouts rerun 2 at once, 1 of them caught)"
        );
        assert_eq!(status, 0);
        assert_eq!(lists["caught.txt"], "a\nb\n");
        assert_eq!(lists["timeout.txt"], "");
        assert_eq!(lists["rerun.txt"], "a\n");
    }

    #[test]
    fn rerun_times_out_twice() {
        let (line, status, lists) = pass("twice", Outcome::Timeout);
        assert_eq!(
            line,
            "weir-mutants: 2 mutants in 0s: 0 missed, 1 caught, 0 unviable, 1 timeouts (1 timeouts rerun 2 at once, 0 of them caught)"
        );
        assert_eq!(status, 3);
        assert_eq!(lists["caught.txt"], "b\n");
        assert_eq!(lists["timeout.txt"], "a\n");
        assert_eq!(lists["rerun.txt"], "a\n");
    }

    #[test]
    fn no_timeout_no_rerun() {
        let root = std::env::temp_dir().join(format!("weir-mutants-none-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let writer = Writer::start(&root, 1).unwrap();
        writer.judge(judged("b", Outcome::Missed(out::Reach::Every), false));
        let rerun = rerun_timeouts(&writer, 8, |_, _| panic!("nothing to rerun")).unwrap();
        assert!(rerun.is_none());
        let counts = writer.finish(&BTreeMap::new(), json!({})).unwrap();
        assert_eq!(summary(1, 0.0, counts, None).1, 2);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// One pass over mutants `f1`, `f2` of function `f` and `g1` of `g` judged in that order by
    /// `outcome`, deferring or not; the summary line, the status, the lists and what the next
    /// pass's `--iterate` would skip.
    fn deferring(
        test: &str,
        on: bool,
        outcome: impl Fn(&str) -> Outcome,
    ) -> (String, u8, BTreeMap<&'static str, String>, BTreeSet<String>) {
        let root = std::env::temp_dir().join(format!("weir-mutants-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let writer = Writer::start(&root, 3).unwrap();
        let deferral = Deferral::new(on);
        for (name, f) in [("f1", "f"), ("f2", "f"), ("g1", "g")] {
            let (o, ..) = deferral
                .judge(("src/a.rs", Some(f)), name, || Ok((outcome(name), 1, 0.0)))
                .unwrap();
            writer.judge(judged(name, o, false));
        }
        let counts = writer.finish(&BTreeMap::new(), json!({})).unwrap();
        let (line, status) = summary(3, 0.0, counts, None);
        let lists = ["missed.txt", "deferred.txt", "sampled.txt"]
            .map(|f| {
                let text = std::fs::read_to_string(root.join(out::DIR).join(f)).unwrap();
                (f, text)
            })
            .into();
        let previous = out::previous(&root);
        std::fs::remove_dir_all(&root).unwrap();
        let skipped = previous.caught.union(&previous.unviable).cloned().collect();
        (line, status, lists, skipped)
    }

    fn caught() -> Outcome {
        Outcome::Caught {
            killer: None,
            how: None,
        }
    }

    /// A survivor defers its function's later mutants, never another function's; they are
    /// listed, fail the pass, and are no key `--iterate` skips, so the next pass runs them.
    #[test]
    fn defer_a_survivors_siblings_to_the_next_pass() {
        let missed = |n: &str| match n {
            "f1" => Outcome::Missed(out::Reach::Every),
            _ => caught(),
        };
        let (line, status, lists, skipped) = deferring("defer", true, missed);
        assert_eq!(
            line,
            "weir-mutants: 3 mutants in 0s: 1 missed, 1 caught, 0 unviable, 0 timeouts, 1 deferred"
        );
        assert_eq!(status, 2);
        assert_eq!(lists["missed.txt"], "f1\n");
        assert_eq!(lists["deferred.txt"], "f2\n");
        assert_eq!(skipped, BTreeSet::from(["g1".to_string()]));
        // `--no-defer` judges it.
        let (line, _, lists, _) = deferring("no-defer", false, missed);
        assert_eq!(
            line,
            "weir-mutants: 3 mutants in 0s: 1 missed, 2 caught, 0 unviable, 0 timeouts"
        );
        assert_eq!(lists["deferred.txt"], "");
    }

    /// A mutant no test reaches cost nothing and says nothing of its siblings; a kill never
    /// defers.
    #[test]
    fn defer_nothing_after_an_unreached_mutant_or_a_kill() {
        let unreached = |n: &str| match n {
            "f1" => Outcome::Missed(out::Reach::None),
            _ => caught(),
        };
        let (_, _, lists, _) = deferring("defer-unreached", true, unreached);
        assert_eq!(lists["deferred.txt"], "");
        let (_, status, lists, _) = deferring("defer-kill", true, |_| caught());
        assert_eq!((status, lists["deferred.txt"].as_str()), (0, ""));
    }

    /// A survivor on a sample is a survivor, defers as one, and is said to rest on its sample.
    #[test]
    fn defer_after_a_survivor_on_a_sample_and_say_so() {
        let sampled = |n: &str| match n {
            "f1" => Outcome::Missed(out::Reach::Sample(vec![out::Sampled {
                target: "std_base",
                run: 20,
                of: 37,
                candidates: 100,
                listed: 3160,
            }])),
            _ => caught(),
        };
        let (line, status, lists, _) = deferring("defer-sample", true, sampled);
        assert_eq!(
            line,
            "weir-mutants: 3 mutants in 0s: 1 missed (1 on a sample), 1 caught, 0 unviable, 0 timeouts, 1 deferred"
        );
        assert_eq!(status, 2);
        assert_eq!(lists["sampled.txt"], "f1\n");
        assert_eq!(lists["deferred.txt"], "f2\n");
    }

    /// The test binary of the memory cap's tests, one target of two tests, `fine` and `grows`
    /// (listed as libtest lists), each passing unmutated and printing its `ok   <name>` line only
    /// at the end, as a custom harness does; `grows` reads /dev/zero into memory without end
    /// under mutant 1, or with `STUB_GROWS` set, and fails if that child dies (as a test whose
    /// `weir` dies).
    const STUB: &str = r#"#!/bin/sh
if [ "$1" = --list ]; then
    [ "$4" = --ignored ] || printf 'fine: test\ngrows: test\n'
    exit 0
fi
out=
for n in "$@"; do
    case "$n" in -*) continue ;; esac
    if [ "$n" = grows ] && { [ "${WEIR_SCHEMA_MUTANT:-}" = 1 ] || [ -n "${STUB_GROWS:-}" ]; }; then
        tail /dev/zero || exit 1
    fi
    out="$out
ok   $n"
done
printf '%s\n' "$out"
"#;

    /// A scratch root holding the stub, and the environment its tests run in under a 64M cap;
    /// `None` (the test skipped, said on stderr) where no user systemd enforces one.
    fn capped_stub(test: &str, vars: Vec<(String, String)>) -> Option<(PathBuf, PathBuf, Env)> {
        use std::os::unix::fs::PermissionsExt;
        let cap = exec::Cap::probe("64M".into()).unwrap()?;
        let root = std::env::temp_dir().join(format!("weir-mutants-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let exe = root.join("stub");
        std::fs::write(&exe, STUB).unwrap();
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
        let env = Env {
            vars,
            cwd: root.clone(),
            cache: suite::cache_dir(&root).unwrap(),
            cap: Some(Arc::new(cap)),
        };
        Some((root, exe, env))
    }

    /// `suite::record` of the stub under `root`, with no mutated function.
    fn record(env: &Env, built: &compile::Built, root: &Path) -> Result<suite::Suite, String> {
        let plan = Plan::default();
        let sources = sources::Sources::new(root, &BTreeMap::new(), &built.exes);
        let o = suite::Options {
            root,
            tree: root,
            sources: &sources,
            plan: &plan,
            workers: 2,
            threads: 1,
            scratch: root,
            report: &root.join("record.tsv"),
            fresh: false,
            known: &Default::default(),
        };
        suite::record(env, built, &o)
    }

    /// A mutant under which a test allocates without end is caught at the cap within seconds,
    /// by that test, named by halving its process's tests, and the pass is a clean one.
    #[test]
    fn cap_catches_a_mutant_that_grows() {
        let _alone = suite::tests::SPAWNING.lock();
        let Some((root, exe, env)) = capped_stub("cap-caught", Vec::new()) else {
            return;
        };
        let built = compile::Built {
            targets: vec!["t"],
            exes: vec![exe.clone()],
        };
        let suite = record(&env, &built, &root).unwrap();
        let writer = Writer::start(&root, 1).unwrap();
        let killers = Mutex::new(BTreeMap::new());
        let ctx = run::Ctx {
            suite: &suite,
            env: &env,
            threads: 2,
            profile: compile::Profile::Gate,
            killers: &killers,
            early: &Mutex::new(BTreeSet::new()),
            logs: writer.log_dir(),
        };
        let start = Instant::now();
        let tested = run::test(&ctx, &[exe], Some(1), &["f"], &suite.all(), "m").unwrap();
        let secs = start.elapsed().as_secs_f64();
        assert!(secs < 20.0, "judged in {secs:.1}s");
        writer.judge(Judged {
            name: "m".into(),
            key: "m".into(),
            outcome: tested.outcome,
            route: "schema",
            tests: tested.tests,
            secs,
            cpu: tested.cpu,
            rerun: false,
        });
        let killers = killers.into_inner().unwrap();
        assert_eq!(killers["f"], ["t::grows"]);
        let counts = writer.finish(&killers, json!({})).unwrap();
        let (line, status) = summary(1, 0.0, counts, None);
        assert_eq!(
            line,
            "weir-mutants: 1 mutants in 0s: 0 missed, 1 caught, 0 unviable, 0 timeouts"
        );
        assert_eq!(status, 0);
        let out = std::fs::read_to_string(root.join(out::DIR).join("outcomes.json")).unwrap();
        let out: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(out["outcomes"][0]["killer"], "t::grows");
        assert_eq!(out["outcomes"][0]["killed"], "killed at the memory cap");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A test that reaches the cap unmutated fails the baseline, naming the test and the
    /// variable.
    #[test]
    fn cap_refuses_a_baseline_over_it() {
        let _alone = suite::tests::SPAWNING.lock();
        let vars = vec![("STUB_GROWS".into(), "1".into())];
        let Some((root, exe, env)) = capped_stub("cap-baseline", vars) else {
            return;
        };
        let built = compile::Built {
            targets: vec!["t"],
            exes: vec![exe],
        };
        let Err(e) = record(&env, &built, &root) else {
            panic!("the baseline passed over the cap");
        };
        println!("{e}");
        assert!(
            e.starts_with("1 tests fail unmutated")
                && e.contains("\nt::grows: killed at the memory cap unmutated (WEIR_MUTANT_MEM=64M): raise WEIR_MUTANT_MEM or set it to off;"),
            "{e}"
        );
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The driver's timeout reaches a test's process group inside its scope, children included.
    #[test]
    fn cap_timeout_reaches_into_the_scope() {
        let _alone = suite::tests::SPAWNING.lock();
        let Some((root, _, env)) = capped_stub("cap-timeout", Vec::new()) else {
            return;
        };
        let pidfile = root.join("pid");
        let mut c = Command::new("/bin/sh");
        c.args(["-c", r#"sleep 300 & echo $! >"$1"; wait"#, "sh"])
            .arg(&pidfile);
        let start = Instant::now();
        let ran = env
            .run(c, &root.join("log"), std::time::Duration::from_secs(1))
            .unwrap();
        assert!(matches!(ran.exit, exec::Exit::TimedOut));
        assert!(start.elapsed().as_secs_f64() < 10.0);
        let pid = std::fs::read_to_string(&pidfile).unwrap();
        let gone = (0..200).any(|_| {
            std::thread::sleep(std::time::Duration::from_millis(10));
            std::fs::read_to_string(format!("/proc/{}/stat", pid.trim())).map_or(true, |s| {
                s.split(") ").nth(1).is_some_and(|r| r.starts_with('Z'))
            })
        });
        assert!(gone, "the test's child {} outlived the timeout", pid.trim());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A synced tree is the checkout's: a changed file rewritten, an unchanged one left as it was
    /// (cargo's times), one the checkout lost removed with its emptied directory, `keep` alone.
    #[test]
    fn a_synced_tree_rewrites_only_what_changed() {
        let root = std::env::temp_dir().join(format!("weir-mutants-sync-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (co, tree) = (root.join("co"), root.join("tree"));
        for (rel, text) in [
            ("a.txt", "a"),
            ("d/b.txt", "b"),
            ("src/lib.rs", "x"),
            ("gone/c", "c"),
        ] {
            std::fs::create_dir_all(co.join(rel).parent().unwrap()).unwrap();
            std::fs::write(co.join(rel), text).unwrap();
        }
        let git = |args: &[&str]| {
            assert!(
                Command::new("git")
                    .current_dir(&co)
                    .args(args)
                    .status()
                    .unwrap()
                    .success()
            );
        };
        git(&["init", "-q"]);
        let keep = BTreeSet::from(["src/lib.rs".to_string()]);
        let keys = sync_tree(&co, &tree, &keep).unwrap();
        assert_eq!(keys.len(), 4);
        assert!(
            !tree.join("src/lib.rs").exists(),
            "kept files are the schema's to write"
        );
        std::fs::create_dir_all(tree.join("src")).unwrap();
        std::fs::write(tree.join("src/lib.rs"), "rewritten").unwrap();
        std::fs::write(tree.join("written-by-a-test"), "w").unwrap();
        let when = |rel: &str| {
            std::fs::metadata(tree.join(rel))
                .unwrap()
                .modified()
                .unwrap()
        };
        let before = when("a.txt");
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(co.join("d/b.txt"), "b2").unwrap();
        std::fs::remove_dir_all(co.join("gone")).unwrap();
        sync_tree(&co, &tree, &keep).unwrap();
        assert_eq!(when("a.txt"), before);
        assert_eq!(std::fs::read_to_string(tree.join("d/b.txt")).unwrap(), "b2");
        assert_eq!(
            std::fs::read_to_string(tree.join("src/lib.rs")).unwrap(),
            "rewritten"
        );
        assert!(!tree.join("gone").exists() && !tree.join("written-by-a-test").exists());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Run by scripts/weir_mutants_test.sh with no `systemd-run` on `PATH`: no cap, no error.
    #[test]
    #[ignore = "needs a PATH without systemd-run"]
    fn cap_absent_without_systemd() {
        assert!(exec::Cap::probe("64M".into()).unwrap().is_none());
    }
}
