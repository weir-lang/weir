//! Program-mutation soundness fuzzer (CONTRIBUTING.md invariant 2).
//!
//! A soundness hole is often a small edit away from a program the checker judges right: a write
//! through an alias, a statement moved under a guard or into a spawned child, a widened type, a
//! renamed binder. This harness applies such edits (`tests/mutator/`) to every program the
//! repository has (`tests/corpus/{accept,reject}/*.w`, the ```weir blocks of docs/core-examples.md,
//! `examples/core/*.w`, `tests/std/*.weir` elaborated with the std they load), prints each mutant with `weir::print`, and judges it. A case of
//! `tests/surface/` first has a local or a parameter put in a carrier (`mutator::carry`), and is then judged as it stands or
//! elaborated and edited on. A mutant the checker
//! accepts must run every explored path without a monitor firing or an ill-formed construct,
//! and neither the checker nor the interpreter may panic, overflow its stack or hang.
//!
//! Mutant `i` depends only on (`WEIR_MUT_SEED`, `i`), so a run's findings do not depend on the
//! number of workers. Workers are child processes (this binary with `WEIR_MUT_WORKER=1`), so a
//! stack overflow or a hang is a finding, not the end of the run, and a worker holding more than
//! `WORKER_RSS` after a mutant is replaced by a fresh one. Each finding class (seed,
//! finding, last operator) is minimised once (delta debugging over items, statements, clauses
//! and wrappers, keeping it accepted and failing the same way) into
//! `target/mutate-failures/<seed>-<i>.w`, the mutant as generated in `<seed>-<i>.orig.w`, or
//! `.orig.weir` of the surface, whose minimised program is what it elaborates to.
//!
//! Env: `WEIR_MUT_SEED` (default 1); `WEIR_MUT_N` mutants (default 1000, the debug smoke
//! budget); `WEIR_MUT_SECS` wall clock instead (with `WEIR_MUT_N` too, whichever ends first);
//! `WEIR_MUT_JOBS` workers (default: available parallelism); `WEIR_MUT_TIMEOUT` seconds per
//! mutant (default 30); `WEIR_MUT_SHRINK_SECS` for all minimisation (default 60, 0 disables);
//! `WEIR_MUT_SHRINK` judged candidates per finding (default 2000); `WEIR_MUT_ONLY` seeds whose
//! name or text contains one of its comma-separated words; `WEIR_MUT_OPS` the comma-separated
//! operators in play (with `carry-local,carry-param` alone, most mutants are the surface's).
//! `WEIR_MUT_REPLAY=<i>` prints mutant `i` and its verdict. The exit status
//! is nonzero when anything was found.

mod common;
#[path = "generator/judge.rs"]
#[allow(dead_code)] // the oracle's core alone
mod judge;
mod mutator;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{BufRead, BufReader, Read, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, ExitCode, Stdio};
use std::str::FromStr;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use common::{OutputWithin, caught, env_num};
use judge::{Failure, Oracle, check_explore, owes_user_unsafe};
use mutator::{Applied, Mut, Op, Rng, Seed};
use weir::Analysis;
use weir::check::Index;
use weir::conform::{Node, Walk};
use weir::interp::{self, ExploreBudget, Limits, Monitor};
use weir::package::FsLoader;
use weir::por::Reduction;

/// Paths explored per accepted mutant, and the fuel per path: mutants that loop must stay cheap.
const MAX_PATHS: usize = 64;
const LIMITS: Limits = Limits {
    fuel: 20_000,
    ..Limits::DEFAULT
};

/// The file the parent writes its seeds to for its workers (`SeedSet::write`): each one's name,
/// whether it is a reject case and may start a mutant, and its text, so a worker parses only
/// the seeds its mutants use instead of loading and elaborating every one again.
const SEEDS_FILE: &str = "WEIR_MUT_SEEDS_FILE";

/// Whether the sets that judge the same mutants every run, the smoke in every landing's gate and
/// `just mutate-set` in `check`, have the carry operators too. At c2f3fab9ee one in 1,000 of their
/// mutants is a finding. `true` the day an hour of carriers finds nothing in either checker (`just
/// mutate-carriers 3600`, `just self-fuzz 3600`: the `carriers:` line); it costs the smoke 1.5 s more
/// on 8 cores.
const FIXED_SETS_CARRY: bool = false;

struct SeedSet {
    seeds: Vec<Seed>,
    /// Indices of accepted programs, and of `tests/corpus/reject` cases: a reject case is a
    /// program next to a hole, and one edit (moving its offending statement under a guard,
    /// into a child) may make it accepted and wrong.
    accepts: Vec<usize>,
    rejects: Vec<usize>,
    /// The same of `tests/surface`, and the reject cases of both that stop when run unchecked: what a
    /// carrier hides from the checker there, a run finds.
    surface: [Vec<usize>; 2],
    firing: [Vec<usize>; 2],
    /// Per seed, whether mutants may start from it (`usable`).
    usable: Vec<bool>,
    /// The operators in play.
    ops: Vec<Op>,
}

impl SeedSet {
    /// `seeds`, of which those `usable` says may start a mutant, under the operators
    /// `WEIR_MUT_OPS` lists (every one by default).
    fn new(seeds: Vec<Seed>, usable: Vec<bool>) -> SeedSet {
        let ops = match std::env::var("WEIR_MUT_OPS") {
            Ok(list) => (list.split(','))
                .map(|n| n.parse().unwrap_or_else(|e| panic!("WEIR_MUT_OPS: {e}")))
                .collect(),
            Err(_) => {
                let carries = FIXED_SETS_CARRY || std::env::var_os("WEIR_MUT_SECS").is_some();
                (Op::ALL.into_iter())
                    .filter(|o| carries || !o.is_carry())
                    .collect()
            }
        };
        let those = |surface: bool, reject: bool| {
            let is = |&i: &usize| seeds[i].surface == surface && seeds[i].reject == reject;
            (0..seeds.len()).filter(is).collect::<Vec<usize>>()
        };
        let firing = |mut of: Vec<usize>| {
            of.retain(|&i| seeds[i].text.contains("UNCHECKED violation"));
            of
        };
        SeedSet {
            firing: [firing(those(false, true)), firing(those(true, true))],
            accepts: those(false, false),
            rejects: those(false, true),
            surface: [those(true, false), those(true, true)],
            usable,
            seeds,
            ops,
        }
    }

    /// The seeds `WEIR_MUT_ONLY` admits, judged (`judge_usable`) for mutants `mutants` of run
    /// `run_seed`, or for every mutant when `None`.
    fn load(run_seed: u64, mutants: Option<Range<u64>>) -> SeedSet {
        let only = std::env::var("WEIR_MUT_ONLY").ok();
        let pats: Option<Vec<&str>> = only.as_deref().map(|o| o.split(',').collect());
        let keep = |name: &str, text: &str| {
            (pats.as_ref()).is_none_or(|ps| ps.iter().any(|p| name.contains(p) || text.contains(p)))
        };
        let mut seeds = mutator::load_seeds(keep);
        if (SeedSet::new(Vec::new(), Vec::new()).ops.iter()).any(|o| o.is_carry()) {
            seeds.extend(mutator::load_surface_seeds(keep));
        }
        assert!(
            pats.is_none() || !seeds.is_empty(),
            "WEIR_MUT_ONLY matches no seed"
        );
        let mut set = SeedSet::new(seeds, Vec::new());
        set.usable = set.judge_usable(run_seed, mutants);
        set
    }

    /// Per seed, whether it may start a mutant: a reject case, or an accepted program that runs
    /// clean. Only the seeds mutants `mutants` consider (`start`) are judged, the others marked
    /// unusable, which none of those mutants reads; a run without a bound judges every seed.
    /// Judging is a check and an exploration per seed, most of a short run's work.
    fn judge_usable(&self, run_seed: u64, mutants: Option<Range<u64>>) -> Vec<bool> {
        let judged: Vec<OnceLock<bool>> = self.seeds.iter().map(|_| OnceLock::new()).collect();
        let usable = |s: usize| {
            *judged[s].get_or_init(|| {
                let seed = &self.seeds[s];
                seed.reject || matches!(judge(&seed.text, seed.surface), Verdict::Clean)
            })
        };
        match mutants {
            Some(range) => {
                let is: Vec<u64> = range.collect();
                common::par_map(&is, |&i| start(self, &mut mutant_rng(run_seed, i), usable));
            }
            None => {
                let all: Vec<usize> = (0..self.seeds.len()).collect();
                common::par_map(&all, |&s| usable(s));
            }
        }
        (judged.into_iter())
            .map(|j| j.into_inner().unwrap_or(false))
            .collect()
    }

    /// A seed for one mutant: a quarter of them start from a reject case. One in five is a surface
    /// case. Where only carry operators are in play, three in four are, and nine in ten start from a
    /// reject case that stops when run.
    fn pick(&self, rng: &mut Rng) -> usize {
        let carries = self.ops.iter().all(|o| o.is_carry());
        let share = if carries { 75 } else { 20 };
        let surface = !self.surface[1].is_empty() && rng.chance(share);
        let (accepts, rejects) = if surface {
            (&self.surface[0], &self.surface[1])
        } else {
            (&self.accepts, &self.rejects)
        };
        let from = if (carries || surface) && rng.chance(90) {
            &self.firing[usize::from(surface)]
        } else if rng.chance(25) {
            rejects
        } else {
            accepts
        };
        (rng.pick(from).copied()).unwrap_or_else(|| rng.below(self.seeds.len()))
    }

    /// Each seed as a `<reject> <surface> <usable> <text bytes> <name>` line followed by its text.
    fn write(&self, path: &Path) {
        let mut out = String::new();
        for (s, &u) in self.seeds.iter().zip(&self.usable) {
            let (r, f, u) = (u8::from(s.reject), u8::from(s.surface), u8::from(u));
            let head = format!("{r} {f} {u} {} {}\n", s.text.len(), s.name);
            out.push_str(&(head + &s.text));
        }
        std::fs::write(path, out).expect("write the workers' seeds");
    }

    /// The seeds the parent wrote (`write`), unparsed.
    fn read(path: &Path) -> SeedSet {
        let all = std::fs::read_to_string(path).expect("read the parent's seeds");
        let (mut rest, mut seeds, mut usable) = (all.as_str(), Vec::new(), Vec::new());
        while let Some((head, tail)) = rest.split_once('\n') {
            let mut f = head.splitn(5, ' ');
            let mut flag = || f.next().expect("seed header") == "1";
            let (reject, surface, u) = (flag(), flag(), flag());
            let len: usize = f.next().and_then(|n| n.parse().ok()).expect("seed length");
            let name = f.next().expect("seed name");
            let (text, after) = tail.split_at(len);
            seeds.push(Seed::new(
                name.to_string(),
                text.to_string(),
                reject,
                surface,
            ));
            usable.push(u);
            rest = after;
        }
        SeedSet::new(seeds, usable)
    }
}

// ---------------------------------------------------------------- mutants

struct Mutant {
    seed: usize,
    ops: Vec<Applied>,
    text: String,
    /// The text is a surface program.
    surface: bool,
}

/// The generator of mutant `i` of run `run_seed`.
fn mutant_rng(run_seed: u64, i: u64) -> Rng {
    Rng::new(run_seed.wrapping_mul(0xA24B_AED4_963E_E407) ^ i.wrapping_mul(0x9FB2_1C65_1E98_DF25))
}

/// A mutant's seed: the first of up to 32 picks that `usable` admits.
fn start(seeds: &SeedSet, rng: &mut Rng, usable: impl Fn(usize) -> bool) -> Option<usize> {
    (0..32).map(|_| seeds.pick(rng)).find(|&s| usable(s))
}

/// Mutant `i` of run `seed`: a usable seed program and a chain of one to four operators. Of a surface
/// seed the carry operators edit the text, and a quarter are then elaborated and edited on.
fn mutant(seeds: &SeedSet, run_seed: u64, i: u64) -> Option<Mutant> {
    let mut rng = mutant_rng(run_seed, i);
    let s = start(seeds, &mut rng, |s| seeds.usable[s])?;
    let seed = &seeds.seeds[s];
    let mut carried = Vec::new();
    let mut p = if seed.surface {
        let mut text = seed.text.clone();
        carried = mutator::carry_surface(&mut text, &mut rng, &seeds.ops);
        if !carried.is_empty() && !rng.chance(25) {
            return Some(Mutant {
                seed: s,
                ops: carried,
                text,
                surface: true,
            });
        }
        let core = mutator::elaborated(&text)?;
        weir::Analysis::new("seed.w", &core).into_program().ok()?
    } else {
        seed.parsed().prog.clone()
    };
    let len =
        1 + usize::from(rng.chance(50)) + usize::from(rng.chance(25)) + usize::from(rng.chance(10));
    let mut m = Mut::new(rng, &seeds.seeds);
    let mut ops = carried;
    ops.extend(mutator::mutate(&mut p, &mut m, len, &seeds.ops));
    if ops.is_empty() {
        return None;
    }
    Some(Mutant {
        seed: s,
        ops,
        text: weir::print::program(&p),
        surface: false,
    })
}

/// An operator chain as the worker protocol and the findings show it.
fn chain(ops: &[Applied]) -> String {
    ops.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" > ")
}

fn parse_chain(s: &str) -> Vec<Applied> {
    if s.is_empty() {
        return vec![];
    }
    (s.split(" > "))
        .map(|o| o.parse().expect("worker operator"))
        .collect()
}

// ---------------------------------------------------------------- the oracle

/// What is wrong with an accepted mutant, or how judging it ended its process.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Kind {
    CheckerPanic,
    InterpPanic,
    Violation(Monitor),
    IllFormed,
    /// A checked `const` initialiser's internal error.
    Comptime,
    /// A checked run took a run-order edge of this kind its check never visited.
    Unconformed(Node),
    Crash,
    Timeout,
}

impl Kind {
    fn of(f: &Failure) -> Kind {
        match f {
            Failure::CheckerPanic(_) => Kind::CheckerPanic,
            Failure::InterpPanic(_) => Kind::InterpPanic,
            Failure::Violation(m) => Kind::Violation(*m),
            Failure::IllFormed(_) => Kind::IllFormed,
            Failure::Comptime(_) => Kind::Comptime,
            Failure::Unconformed(n, _) => Kind::Unconformed(*n),
        }
    }

    /// The order findings are tallied in.
    fn rank(&self) -> (u8, usize) {
        match self {
            Kind::CheckerPanic => (0, 0),
            Kind::InterpPanic => (1, 0),
            Kind::Violation(m) => (2, Monitor::ALL.iter().position(|x| x == m).expect("listed")),
            Kind::IllFormed => (3, 0),
            Kind::Comptime => (4, 0),
            Kind::Unconformed(n) => (5, Node::ALL.iter().position(|x| x == n).expect("listed")),
            Kind::Crash => (6, 0),
            Kind::Timeout => (7, 0),
        }
    }
}

impl Ord for Kind {
    fn cmp(&self, o: &Kind) -> std::cmp::Ordering {
        self.rank().cmp(&o.rank())
    }
}

impl PartialOrd for Kind {
    fn partial_cmp(&self, o: &Kind) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::CheckerPanic => f.write_str("checker-panic"),
            Kind::InterpPanic => f.write_str("interp-panic"),
            Kind::Violation(m) => write!(f, "violation[{m}]"),
            Kind::IllFormed => f.write_str("ill-formed"),
            Kind::Comptime => f.write_str("comptime"),
            Kind::Unconformed(n) => write!(f, "unconformed[{}]", n.name()),
            Kind::Crash => f.write_str("crash"),
            Kind::Timeout => f.write_str("timeout"),
        }
    }
}

impl FromStr for Kind {
    type Err = String;
    fn from_str(s: &str) -> Result<Kind, String> {
        Ok(match s {
            "checker-panic" => Kind::CheckerPanic,
            "interp-panic" => Kind::InterpPanic,
            "ill-formed" => Kind::IllFormed,
            "comptime" => Kind::Comptime,
            "crash" => Kind::Crash,
            "timeout" => Kind::Timeout,
            _ => {
                let bracketed = |prefix: &str| s.strip_prefix(prefix)?.strip_suffix(']');
                if let Some(n) = bracketed("unconformed[") {
                    return (Node::ALL.iter().copied())
                        .find(|x| x.name() == n)
                        .map(Kind::Unconformed)
                        .ok_or_else(|| format!("no run-order node `{n}`"));
                }
                let m = bracketed("violation[").ok_or_else(|| format!("bad finding kind `{s}`"))?;
                Kind::Violation(
                    (Monitor::ALL.iter().copied())
                        .find(|x| x.to_string() == m)
                        .ok_or_else(|| format!("no monitor `{m}`"))?,
                )
            }
        })
    }
}

/// A judged mutant's status in the worker protocol.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Status {
    /// No operator applied.
    NoMutant,
    /// The harness itself panicked building the mutant.
    Harness,
    Unparsed,
    Rejected,
    Clean,
    Found(Kind),
}

impl Status {
    fn accepted(&self) -> bool {
        matches!(self, Status::Clean | Status::Found(_))
    }
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Status::NoMutant => f.write_str("none"),
            Status::Harness => f.write_str("harness"),
            Status::Unparsed => f.write_str("parse"),
            Status::Rejected => f.write_str("rej"),
            Status::Clean => f.write_str("ok"),
            Status::Found(k) => write!(f, "F:{k}"),
        }
    }
}

impl FromStr for Status {
    type Err = String;
    fn from_str(s: &str) -> Result<Status, String> {
        Ok(match s {
            "none" => Status::NoMutant,
            "harness" => Status::Harness,
            "parse" => Status::Unparsed,
            "rej" => Status::Rejected,
            "ok" => Status::Clean,
            _ => Status::Found(
                (s.strip_prefix("F:"))
                    .ok_or_else(|| format!("bad status `{s}`"))?
                    .parse()?,
            ),
        })
    }
}

enum Verdict {
    /// No program, for this rule of the parser's or the elaborator's.
    Unparsed(String),
    /// Refused, first for this rule.
    Rejected(String),
    /// Accepted, and every explored path ended in an outcome or ran out of fuel.
    Clean,
    Finding {
        kind: Kind,
        detail: String,
    },
}

impl Verdict {
    fn status(&self) -> Status {
        match self {
            Verdict::Unparsed(_) => Status::Unparsed,
            Verdict::Rejected(_) => Status::Rejected,
            Verdict::Clean => Status::Clean,
            Verdict::Finding { kind, .. } => Status::Found(kind.clone()),
        }
    }
}

/// `src`, of Core W or of the `surface`, analysed; a panic doing so is the checker's.
fn analyse(src: &str, surface: bool) -> Result<Analysis, Failure> {
    let path = if surface { "mutant.weir" } else { "mutant.w" };
    caught(|| Analysis::load(path, src, &FsLoader, Default::default()))
        .map_err(Failure::CheckerPanic)
}

fn judge(src: &str, surface: bool) -> Verdict {
    match analyse(src, surface) {
        Ok(an) => judge_in(&an),
        Err(f) => Verdict::Finding {
            kind: Kind::of(&f),
            detail: f.to_string(),
        },
    }
}

fn judge_in(an: &Analysis) -> Verdict {
    let explore = |idx: &Index<'_>, walk: &mut Walk| {
        // A mutant whose first path runs out of fuel usually loops on every path: one path is
        // enough to judge it.
        let paths = ExploreBudget::paths(1);
        let first = interp::explore(idx, "main", LIMITS, paths, Reduction::None, Some(walk));
        if first.stopped.is_some() || first.inconclusive > 0 || first.exhaustive() {
            first
        } else {
            let paths = ExploreBudget::paths(MAX_PATHS);
            interp::explore(idx, "main", LIMITS, paths, Reduction::None, Some(walk))
        }
    };
    let finding = |f: &Failure, detail: String| Verdict::Finding {
        kind: Kind::of(f),
        detail,
    };
    match check_explore(an, explore) {
        Err(weir::Failure::Parse(_)) => Verdict::Unparsed("W-Parse".to_string()),
        Err(weir::Failure::Surface(es)) => {
            Verdict::Unparsed(es.first().map_or(String::new(), |e| e.rule.to_string()))
        }
        Ok(Oracle::Rejected(r)) => Verdict::Rejected(r.diags[0].rule.to_string()),
        Ok(Oracle::Explored(_)) => Verdict::Clean,
        Ok(Oracle::Unsound(f)) => finding(&f, f.to_string()),
        Ok(Oracle::Stopped {
            failure,
            coins,
            run,
        }) => {
            if owes_user_unsafe(an, &run) {
                return Verdict::Clean;
            }
            let shown = an.sources().show(&run);
            finding(&failure, format!("{shown} (coin: {coins})"))
        }
    }
}

fn fail_dir() -> PathBuf {
    let d = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/mutate-failures");
    std::fs::create_dir_all(&d).expect("create target/mutate-failures");
    d
}

/// Writes `<seed>-<i>.w` (minimised) and `<seed>-<i>.orig.w`, or `.orig.weir`; returns the minimised
/// path.
fn write_finding(f: &Found, run_seed: u64, orig: &str, min: &str) -> PathBuf {
    let header = format!(
        "// mutate: {} on {} by {} (mutant {}, WEIR_MUT_SEED={run_seed})\n// {}\n",
        f.kind,
        f.seed,
        chain(&f.ops),
        f.i,
        f.detail.lines().next().unwrap_or("")
    );
    let dir = fail_dir();
    let base = format!("{}-{}", f.seed, f.i);
    let ext = if f.surface { "weir" } else { "w" };
    std::fs::write(
        dir.join(format!("{base}.orig.{ext}")),
        format!("{header}{orig}"),
    )
    .expect("write");
    let path = dir.join(format!("{base}.w"));
    std::fs::write(&path, format!("{header}{min}")).expect("write");
    path
}

// ---------------------------------------------------------------- worker protocol

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\t', "\\t")
}

fn unesc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match it.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some(c) => out.push(c),
            None => {}
        }
    }
    out
}

#[derive(Clone)]
struct Found {
    i: u64,
    seed: String,
    ops: Vec<Applied>,
    kind: Kind,
    detail: String,
    /// The mutant's text, for findings that killed the worker.
    text: Option<String>,
    /// The mutant is a surface program.
    surface: bool,
}

/// What a finding on `text` is minimised from: Core W, that of a surface program where it `fails` too.
fn to_shrink(text: &str, surface: bool, fails: &mut dyn FnMut(&str) -> bool) -> String {
    let core = surface.then(|| mutator::elaborated(text)).flatten();
    core.filter(|c| fails(c))
        .unwrap_or_else(|| text.to_string())
}

/// One worker process: reads `m <i>` (judge mutant `i`) and `s <i> <budget> <secs>`
/// (minimise it) from stdin. Before judging it prints `g` with the mutant, so a crash or hang
/// leaves the parent the program; then `r` with the verdict. Fields are tab-separated, empty
/// when there is nothing to say.
fn worker(run_seed: u64) {
    let path = std::env::var_os(SEEDS_FILE).expect("the parent passes WEIR_MUT_SEEDS_FILE");
    let seeds = SeedSet::read(Path::new(&path));
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    // Loading the seeds is not any mutant's time: the driver starts timing after this line.
    _ = writeln!(out, "ready");
    _ = out.flush();
    for line in stdin.lock().lines() {
        let line = line.expect("stdin");
        let mut words = line.split(' ');
        let cmd = words.next().unwrap_or("");
        let i: u64 = words.next().and_then(|w| w.parse().ok()).expect("index");
        let m = match caught(|| mutant(&seeds, run_seed, i)) {
            Ok(Some(m)) => m,
            Ok(None) => {
                _ = writeln!(out, "r\t{i}\t{}\t\t\t", Status::NoMutant);
                continue;
            }
            Err(e) => {
                _ = writeln!(out, "r\t{i}\t{}\t\t\t{}", Status::Harness, esc(&e));
                continue;
            }
        };
        let name = &seeds.seeds[m.seed].name;
        let ops = chain(&m.ops);
        match cmd {
            "m" => {
                let of = if m.surface { "weir" } else { "w" };
                _ = writeln!(out, "g\t{i}\t{name}\t{ops}\t{of}\t{}", esc(&m.text));
                _ = out.flush();
                let v = judge(&m.text, m.surface);
                let detail = match &v {
                    Verdict::Finding { detail: s, .. }
                    | Verdict::Unparsed(s)
                    | Verdict::Rejected(s) => s.as_str(),
                    Verdict::Clean => "",
                };
                let status = v.status();
                _ = writeln!(out, "r\t{i}\t{status}\t{name}\t{ops}\t{}", esc(detail));
            }
            "s" => {
                let budget: usize = words.next().and_then(|w| w.parse().ok()).unwrap_or(2000);
                let secs: u64 = words.next().and_then(|w| w.parse().ok()).unwrap_or(30);
                let Verdict::Finding { kind, detail } = judge(&m.text, m.surface) else {
                    _ = writeln!(out, "s\t{i}\t");
                    continue;
                };
                let f = Found {
                    i,
                    seed: name.clone(),
                    ops: m.ops.clone(),
                    kind: kind.clone(),
                    detail,
                    text: None,
                    surface: m.surface,
                };
                write_finding(&f, run_seed, &m.text, &m.text);
                let deadline = Instant::now() + Duration::from_secs(secs);
                let mut fails = |t: &str| matches!(judge(t, false), Verdict::Finding { kind: k, .. } if k == kind);
                let from = to_shrink(&m.text, m.surface, &mut fails);
                let (min, _) = mutator::minimise(&from, budget, deadline, &mut fails);
                let path = write_finding(&f, run_seed, &m.text, &min);
                _ = writeln!(out, "s\t{i}\t{}", path.display());
            }
            _ => panic!("unknown worker command {line}"),
        }
        _ = out.flush();
    }
}

/// `WEIR_MUT_ONE=<file>`: judge one program and exit (the crash minimiser's probe, which reads
/// only how the process ends).
fn one(path: &str) {
    judge(&std::fs::read_to_string(path).expect("read"), false);
}

/// How far past its timeout, in wall time, a mutant whose worker has used less CPU than the
/// timeout still runs: a loaded host (load 100 on 32 cores) starved workers into false timeouts.
const STARVED_GRACE: u32 = 10;

struct Proc {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<String>,
    /// Returns the tail of the worker's stderr once it exits.
    stderr: JoinHandle<String>,
}

/// A worker of run `run_seed`, reading the seeds the parent wrote to `seeds`.
fn spawn_worker(run_seed: u64, seeds: &Path) -> Proc {
    let mut child = Command::new(std::env::current_exe().expect("current exe"))
        .env("WEIR_MUT_WORKER", "1")
        .env("WEIR_MUT_SEED", run_seed.to_string())
        .env(SEEDS_FILE, seeds)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn worker");
    let stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut stderr = child.stderr.take().expect("stderr");
    let (tx, rx) = channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            let Ok(line) = line else { break };
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    let stderr = std::thread::spawn(move || {
        let mut tail = String::new();
        let mut buf = [0u8; 4096];
        while let Ok(n) = stderr.read(&mut buf) {
            if n == 0 {
                break;
            }
            tail.push_str(&String::from_utf8_lossy(&buf[..n]));
            if tail.len() > 4096 {
                let cut = tail.len() - 2048;
                let cut = (cut..tail.len())
                    .find(|&k| tail.is_char_boundary(k))
                    .unwrap_or(0);
                tail.drain(..cut);
            }
        }
        tail
    });
    // A worker that dies while loading is found dead at its first mutant.
    if let Ok(l) = rx.recv_timeout(common::TOOL_LIMIT) {
        assert_eq!(l, "ready", "worker's first line");
    }
    Proc {
        child,
        stdin,
        rx,
        stderr,
    }
}

impl Proc {
    fn send(&mut self, cmd: &str) {
        _ = writeln!(self.stdin, "{cmd}");
        _ = self.stdin.flush();
    }

    /// CPU time the worker has used, every thread summed (`/proc/<pid>/task/*/schedstat`, in
    /// nanoseconds), or `None` where procfs is unavailable.
    fn cpu(&self) -> Option<Duration> {
        let tasks = std::fs::read_dir(format!("/proc/{}/task", self.child.id())).ok()?;
        let mut ns = 0u64;
        for t in tasks.flatten() {
            let stat = std::fs::read_to_string(t.path().join("schedstat")).ok()?;
            ns += stat.split_whitespace().next()?.parse::<u64>().ok()?;
        }
        Some(Duration::from_nanos(ns))
    }

    /// What the worker holds resident (`/proc/<pid>/status` `VmRSS`), or `None` where procfs
    /// is unavailable.
    fn rss(&self) -> Option<u64> {
        let status = std::fs::read_to_string(format!("/proc/{}/status", self.child.id())).ok()?;
        let kib = status.lines().find_map(|l| l.strip_prefix("VmRSS:"))?;
        Some(kib.split_whitespace().next()?.parse::<u64>().ok()? << 10)
    }

    /// Kills the worker; what it last wrote to stderr.
    fn kill(mut self) -> String {
        _ = self.child.kill();
        let status = self.child.wait().map(|s| s.to_string()).unwrap_or_default();
        let err = self.stderr.join().unwrap_or_default();
        let last: Vec<&str> = err.lines().rev().take(3).collect();
        let last: Vec<&str> = last.into_iter().rev().collect();
        format!("{status}: {}", last.join(" | "))
    }
}

// ---------------------------------------------------------------- the run

struct Rec {
    i: u64,
    status: Status,
    seed: String,
    ops: Vec<Applied>,
    detail: String,
    /// The mutant, kept for findings.
    text: Option<String>,
    /// The mutant is a surface program.
    surface: bool,
    /// Wall time to judge it.
    secs: f64,
    /// CPU time the worker spent on it, where procfs tells (`Proc::cpu`).
    cpu: Option<f64>,
}

enum Reply {
    Line(String),
    Dead,
    Timeout,
}

fn reply(p: &Proc, deadline: Instant) -> Reply {
    match p
        .rx
        .recv_timeout(deadline.saturating_duration_since(Instant::now()))
    {
        Ok(l) => Reply::Line(l),
        Err(RecvTimeoutError::Disconnected) => Reply::Dead,
        Err(RecvTimeoutError::Timeout) => Reply::Timeout,
    }
}

/// Judges mutants `next..n` on one worker until the budget ends.
fn drive(
    run_seed: u64,
    seeds: &Path,
    next: &AtomicUsize,
    n: usize,
    stop: Instant,
    timeout: Duration,
) -> Vec<Rec> {
    let mut out = Vec::new();
    let mut p = spawn_worker(run_seed, seeds);
    loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n || Instant::now() >= stop {
            break;
        }
        p.send(&format!("m {i}"));
        let began = Instant::now();
        let cpu_began = p.cpu();
        let used = |p: &Proc| (cpu_began.zip(p.cpu())).map(|(a, b)| b.saturating_sub(a));
        let mut deadline = began + timeout;
        let mut made: Option<(String, Vec<Applied>, String, bool)> = None;
        let rec = loop {
            match reply(&p, deadline) {
                Reply::Line(l) => {
                    let f: Vec<&str> = l.splitn(6, '\t').collect();
                    match f.as_slice() {
                        ["g", _, seed, o, of, text] => {
                            let of = *of == "weir";
                            made = Some((seed.to_string(), parse_chain(o), unesc(text), of));
                        }
                        ["r", _, status, seed, o, detail] => {
                            let status: Status = status.parse().expect("worker status");
                            let found = matches!(status, Status::Found(_));
                            let made = made.take();
                            break Rec {
                                surface: made.as_ref().is_some_and(|m| m.3),
                                i: i as u64,
                                status,
                                seed: seed.to_string(),
                                ops: parse_chain(o),
                                detail: unesc(detail),
                                text: made.filter(|_| found).map(|m| m.2),
                                secs: began.elapsed().as_secs_f64(),
                                cpu: used(&p).map(|d| d.as_secs_f64()),
                            };
                        }
                        _ => panic!("bad worker line: {l}"),
                    }
                }
                Reply::Timeout
                    if let Some(used) = used(&p)
                        && used < timeout
                        && began.elapsed() < timeout * STARVED_GRACE =>
                {
                    // A worker starved by a loaded host, not one looping: give it the CPU time the
                    // timeout promised before calling it a finding.
                    deadline = Instant::now() + (timeout - used);
                }
                r @ (Reply::Dead | Reply::Timeout) => {
                    let what = if matches!(r, Reply::Dead) {
                        Kind::Crash
                    } else {
                        Kind::Timeout
                    };
                    let cpu = used(&p).map(|d| d.as_secs_f64());
                    let old = std::mem::replace(&mut p, spawn_worker(run_seed, seeds));
                    let err = old.kill();
                    let (seed, ops, text, surface) = made.take().unwrap_or_default();
                    break Rec {
                        i: i as u64,
                        status: Status::Found(what),
                        seed,
                        ops,
                        detail: err,
                        text: Some(text),
                        surface,
                        secs: began.elapsed().as_secs_f64(),
                        cpu,
                    };
                }
            }
        };
        out.push(rec);
        // Its parses only grow: a fresh worker parses again the seeds its next mutants use.
        if p.rss().is_some_and(|b| b > WORKER_RSS) {
            std::mem::replace(&mut p, spawn_worker(run_seed, seeds)).kill();
        }
    }
    p.kill();
    out
}

/// Minimises a finding that kills its process, one probe process per candidate.
fn minimise_crash(
    f: &Found,
    run_seed: u64,
    timeout: Duration,
    budget: usize,
    deadline: Instant,
) -> PathBuf {
    let text = f.text.clone().unwrap_or_default();
    let probe = fail_dir().join(format!(".probe-{}.w", f.i));
    let mut dies = |t: &str| {
        std::fs::write(&probe, t).expect("write probe");
        let run = Command::new(std::env::current_exe().expect("exe"))
            .env("WEIR_MUT_ONE", &probe)
            .output_within(timeout);
        match run {
            Ok(out) => f.kind == Kind::Crash && !out.status.success(),
            Err(e) if e.kind() == std::io::ErrorKind::TimedOut => f.kind == Kind::Timeout,
            Err(e) => panic!("spawn probe: {e}"),
        }
    };
    let from = to_shrink(&text, f.surface, &mut dies);
    let (min, _) = mutator::minimise(&from, budget, deadline, &mut dies);
    _ = std::fs::remove_file(&probe);
    write_finding(f, run_seed, &text, &min)
}

/// What one worker may hold resident after a mutant before it is replaced: it keeps the parse of
/// every seed its mutants used, as a start or as a splice donor (`Mut::donor`, any seed), 17.7
/// MiB for each of the 143 `tests/std` programs (the std they load elaborated) and 0.3 MiB for
/// each of 5462 others at 7f445f940, 4.1 GiB once it has used them all, and nothing else from
/// one mutant to the next (decision 6794). Twenty workers so grew past 48 GiB (decision 6640);
/// replaced at 1 GiB, a worker parses its seeds again, 2.3 ms of CPU a seed on average.
const WORKER_RSS: u64 = 1 << 30;

/// What one worker may hold: `WORKER_RSS` and one mutant's own, which was at most 245 MiB over
/// the fixed set at 7f445f940.
const WORKER_BYTES: u64 = WORKER_RSS + (WORKER_RSS >> 1);

/// One worker per CPU, but no more than free memory holds, the host's or this process's
/// cgroup's, whichever is less: at 32 CPUs the CPU count alone asked for 92 GiB and took
/// down a 125 GiB host running other work.
fn default_jobs() -> usize {
    let cpus = std::thread::available_parallelism().map_or(4, |n| n.get());
    let host = std::fs::read_to_string("/proc/meminfo").ok().and_then(|m| {
        let line = m.lines().find(|l| l.starts_with("MemAvailable:"))?;
        line.split_whitespace()
            .nth(1)?
            .parse::<u64>()
            .ok()
            .map(|kib| kib << 10)
    });
    let cgroup = cgroup_free();
    let free = match (host, cgroup) {
        (Some(h), Some(c)) => Some(h.min(c)),
        (h, c) => h.or(c),
    };
    let jobs = free.map_or(cpus, |b| cpus.min((b / WORKER_BYTES).max(1) as usize));
    if jobs < cpus {
        let mib = |b: Option<u64>| b.map_or("none".to_string(), |b| format!("{} MiB", b >> 20));
        println!(
            "mutate: {jobs} workers, not {cpus}: free memory {} on the host, {} in the cgroup",
            mib(host),
            mib(cgroup)
        );
    }
    jobs
}

/// What this process's cgroup (v2) may still take, when it has a limit: `memory.max` less
/// `memory.current`, which counts the page cache, plus the inactive file pages the kernel
/// reclaims first.
fn cgroup_free() -> Option<u64> {
    let line = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let path = line.lines().find_map(|l| l.strip_prefix("0::"))?;
    let dir = std::path::Path::new("/sys/fs/cgroup").join(path.trim_start_matches('/'));
    let read = |f: &str| std::fs::read_to_string(dir.join(f)).ok();
    let num = |f: &str| read(f)?.trim().parse::<u64>().ok();
    let inactive_file = read("memory.stat").and_then(|s| {
        (s.lines()).find_map(|l| l.strip_prefix("inactive_file ")?.trim().parse::<u64>().ok())
    });
    let used = num("memory.current")?.saturating_sub(inactive_file.unwrap_or(0));
    Some(num("memory.max")?.saturating_sub(used))
}

fn main() -> ExitCode {
    let run_seed = env_num("WEIR_MUT_SEED").unwrap_or(1);
    if let Ok(path) = std::env::var("WEIR_MUT_ONE") {
        common::on_big_stack(move || one(&path));
        return ExitCode::SUCCESS;
    }
    if std::env::var_os("WEIR_MUT_WORKER").is_some() {
        common::on_big_stack(move || worker(run_seed));
        return ExitCode::SUCCESS;
    }
    let secs = env_num("WEIR_MUT_SECS");
    let n = env_num("WEIR_MUT_N").map_or(if secs.is_some() { usize::MAX } else { 1000 }, |n| {
        n as usize
    });
    let replay = env_num("WEIR_MUT_REPLAY");
    let mutants = match replay {
        Some(i) => Some(i..i + 1),
        None => (n != usize::MAX).then_some(0..n as u64),
    };
    let seeds = SeedSet::load(run_seed, mutants);
    if let Some(i) = replay {
        return common::on_big_stack(move || {
            let Some(m) = mutant(&seeds, run_seed, i) else {
                println!("mutant {i}: no operator applied");
                return ExitCode::SUCCESS;
            };
            println!(
                "// {} by {}\n{}",
                seeds.seeds[m.seed].name,
                chain(&m.ops),
                m.text
            );
            let an = match analyse(&m.text, m.surface) {
                Ok(an) => an,
                Err(f) => {
                    println!("{}: {f}", Kind::of(&f));
                    return ExitCode::SUCCESS;
                }
            };
            match judge_in(&an) {
                Verdict::Unparsed(rule) => println!("unparsed: {rule}"),
                Verdict::Rejected(_) => {
                    let sm = an.sources();
                    for d in &an.report().expect("parses").diags {
                        println!("{}", sm.show(d));
                    }
                }
                Verdict::Clean => println!("clean"),
                Verdict::Finding { kind, detail } => println!("{kind}: {detail}"),
            }
            ExitCode::SUCCESS
        });
    }
    let jobs = env_num("WEIR_MUT_JOBS")
        .map_or_else(default_jobs, |j| j as usize)
        .min(n);
    // On disk under target/, unique to this run: workers read it until the run ends.
    let seeds_file =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("mutate-seeds-{}", std::process::id()));
    seeds.write(&seeds_file);
    drop(seeds);
    let seeds = seeds_file.as_path();
    let timeout = Duration::from_secs(env_num("WEIR_MUT_TIMEOUT").unwrap_or(30));
    let shrink_secs = env_num("WEIR_MUT_SHRINK_SECS").unwrap_or(60);
    let shrink = env_num("WEIR_MUT_SHRINK").unwrap_or(2000) as usize;
    let start = Instant::now();
    let stop = secs.map_or(start + Duration::from_secs(1 << 40), |s| {
        start + Duration::from_secs(s)
    });

    let next = AtomicUsize::new(0);
    let mut recs: Vec<Rec> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..jobs)
            .map(|_| s.spawn(|| drive(run_seed, seeds, &next, n, stop, timeout)))
            .collect();
        hs.into_iter()
            .flat_map(|h| h.join().expect("driver"))
            .collect()
    });
    recs.sort_by_key(|r| r.i);
    let elapsed = start.elapsed();

    // Tallies.
    let mut by_op: BTreeMap<Op, (usize, usize, usize)> = BTreeMap::new();
    let mut by_kind: BTreeMap<Kind, usize> = BTreeMap::new();
    let mut by_rule: BTreeMap<&str, usize> = BTreeMap::new();
    let (mut accepted, mut unparsed, mut harness) = (0, 0, 0);
    let mut found: Vec<Found> = Vec::new();
    for r in &recs {
        let acc = r.status.accepted();
        accepted += usize::from(acc);
        unparsed += usize::from(r.status == Status::Unparsed);
        if matches!(r.status, Status::Unparsed | Status::Rejected) {
            *by_rule.entry(&r.detail).or_default() += 1;
        }
        if r.status == Status::Harness {
            harness += 1;
            println!("harness error on mutant {}: {}", r.i, r.detail);
        }
        let ops: BTreeSet<Op> = r.ops.iter().map(|a| a.op).collect();
        for op in ops {
            let e = by_op.entry(op).or_default();
            e.0 += 1;
            e.1 += usize::from(acc);
            e.2 += usize::from(matches!(r.status, Status::Found(_)));
        }
        if let Status::Found(kind) = &r.status {
            *by_kind.entry(kind.clone()).or_default() += 1;
            found.push(Found {
                i: r.i,
                seed: r.seed.clone(),
                ops: r.ops.clone(),
                kind: kind.clone(),
                detail: r.detail.clone(),
                text: r.text.clone(),
                surface: r.surface,
            });
        }
    }

    // One minimisation per class: (seed, finding, last operator).
    let mut classes: BTreeMap<(String, Kind, Option<Op>), Vec<usize>> = BTreeMap::new();
    for (k, f) in found.iter().enumerate() {
        let last = f.ops.last().map(|a| a.op);
        classes
            .entry((f.seed.clone(), f.kind.clone(), last))
            .or_default()
            .push(k);
    }
    let firsts: Vec<usize> = classes.values().map(|v| v[0]).collect();
    let mut paths: BTreeMap<usize, PathBuf> = BTreeMap::new();
    if shrink_secs > 0 && !firsts.is_empty() {
        let deadline = Instant::now() + Duration::from_secs(shrink_secs);
        let queue = AtomicUsize::new(0);
        let shrink_one = |p: &mut Proc, k: usize| -> Option<PathBuf> {
            let f = &found[k];
            if matches!(f.kind, Kind::Crash | Kind::Timeout) {
                return Some(minimise_crash(f, run_seed, timeout, shrink, deadline));
            }
            let left = deadline.saturating_duration_since(Instant::now());
            p.send(&format!("s {} {shrink} {}", f.i, left.as_secs()));
            loop {
                match reply(p, deadline + timeout) {
                    Reply::Line(l) if l.starts_with("s\t") => {
                        let path = l.splitn(3, '\t').nth(2).filter(|p| !p.is_empty());
                        return path.map(PathBuf::from);
                    }
                    Reply::Line(_) => continue,
                    Reply::Dead | Reply::Timeout => {
                        std::mem::replace(p, spawn_worker(run_seed, seeds)).kill();
                        return None;
                    }
                }
            }
        };
        paths = std::thread::scope(|s| {
            let hs: Vec<_> = (0..jobs.min(firsts.len()))
                .map(|_| {
                    s.spawn(|| {
                        let mut p = spawn_worker(run_seed, seeds);
                        let mut got = Vec::new();
                        while let Some(&k) = firsts.get(queue.fetch_add(1, Ordering::Relaxed)) {
                            got.extend(shrink_one(&mut p, k).map(|path| (k, path)));
                        }
                        p.kill();
                        got
                    })
                })
                .collect();
            hs.into_iter()
                .flat_map(|h| h.join().expect("shrinker"))
                .collect()
        });
    }

    for ((seed, kind, _), ks) in &classes {
        let f = &found[ks[0]];
        let at = paths.get(&ks[0]).map_or_else(
            || "(not minimised)".to_string(),
            |p| p.display().to_string(),
        );
        println!(
            "FINDING {kind} on {seed}: mutant {} by {} ({} like it) -> {at}\n    {}",
            f.i,
            chain(&f.ops),
            ks.len(),
            f.detail.lines().next().unwrap_or("")
        );
    }
    // The measure of how near either checker is to no holes, one line to compare days by
    // (selfhost/fuzz.weir prints the same): mutants, findings, and their classes by seed and monitor.
    if by_op.keys().all(|o| o.is_carry()) {
        let kinds: BTreeSet<(&str, &Kind)> = classes
            .keys()
            .map(|(seed, kind, _)| (seed.as_str(), kind))
            .collect();
        println!("carriers: {}, {}, {}", recs.len(), found.len(), kinds.len());
    }
    let yields: Vec<String> = by_op
        .iter()
        .map(|(op, (applied, acc, fd))| {
            let op = op.name();
            if *fd > 0 {
                format!("{op} {acc}/{applied} ({fd} findings)")
            } else {
                format!("{op} {acc}/{applied}")
            }
        })
        .collect();
    let kinds: Vec<String> = by_kind.iter().map(|(k, n)| format!("{k} {n}")).collect();
    println!(
        "mutate: {} mutants, {accepted} accepted, {unparsed} unparsed, {} findings ({} classes) in {:.1}s on {jobs} workers (WEIR_MUT_SEED={run_seed})",
        recs.len(),
        found.len(),
        classes.len(),
        elapsed.as_secs_f64(),
    );
    println!(
        "mutate: per-operator yield (accepted/applied): {}",
        yields.join(", ")
    );
    let mut rules: Vec<(&str, usize)> = by_rule.into_iter().collect();
    rules.sort_by_key(|&(r, n)| (std::cmp::Reverse(n), r));
    let rules: Vec<String> = rules.iter().map(|(r, n)| format!("{r} {n}")).collect();
    println!("mutate: rejected by: {}", rules.join(", "));
    if !kinds.is_empty() {
        println!("mutate: findings by monitor: {}", kinds.join(", "));
    }
    // Wall time and CPU time apart: a mutant slow only in wall time was starved, not slow.
    let mut slow: Vec<&Rec> = recs.iter().collect();
    slow.sort_by(|a, b| b.secs.total_cmp(&a.secs));
    let slow: Vec<String> = (slow.iter().take(3))
        .map(|r| match r.cpu {
            Some(c) => format!("{} {:.2}s, {c:.2}s CPU ({})", r.i, r.secs, r.status),
            None => format!("{} {:.2}s ({})", r.i, r.secs, r.status),
        })
        .collect();
    println!("mutate: slowest: {}", slow.join(", "));
    let hungry = (recs.iter())
        .filter_map(|r| Some((r.i, r.cpu?)))
        .max_by(|a, b| a.1.total_cmp(&b.1));
    if let Some((i, c)) = hungry {
        println!("mutate: most CPU: {i} {c:.2}s");
    }
    // Every finding as generated, for classifying them by hole (WEIR_MUT_KEEP=1).
    if std::env::var_os("WEIR_MUT_KEEP").is_some() {
        let dir = fail_dir().join("all");
        std::fs::create_dir_all(&dir).expect("create all/");
        for f in &found {
            let text = format!(
                "// mutate: {} on {} by {} (mutant {}, WEIR_MUT_SEED={run_seed})\n{}",
                f.kind,
                f.seed,
                chain(&f.ops),
                f.i,
                f.text.as_deref().unwrap_or("")
            );
            let ext = if f.surface { "weir" } else { "w" };
            std::fs::write(dir.join(format!("{}-{}.{ext}", f.seed, f.i)), text).expect("write");
        }
    }
    _ = std::fs::remove_file(seeds);
    if found.is_empty() && harness == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
