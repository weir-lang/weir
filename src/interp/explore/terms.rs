//! The terms of a search: what a caller gives an [`explore`] (`ExploreBudget`, `Steer`,
//! `StopOn`, a `Watch`) and what it gives back (`Exploration` and its printing, `Progress`,
//! `PathRecord`, `ExploreCounts`).

use std::fmt;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::coins::CoinPath;
use crate::exit::Exit;
use crate::interp::{Explained, Outcome, RunResult, StopReason};
use crate::syntax::{Render, SourceMap};

/// The path an [`explore`] stopped at: the choices that reach it, and why it stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stopped {
    pub coins: CoinPath,
    pub reason: StopReason,
}

/// Which paths end an [`explore_on`] before the choices run out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StopOn {
    /// A violation or an ill-formed construct.
    #[default]
    Violation,
    /// Those, and an outcome that is no value: a halt or an unwind (`explore
    /// --stop-on-failure`), as a simulation's failed check ends.
    Failure,
}

/// The first path that ended in a halt or an unwind, under `StopOn::Failure`: the choices that
/// reach it (replayable with [`run_path`], `weir run --coins`), its run, and what each of its
/// rare answers did ([`explain_path`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failed {
    pub coins: CoinPath,
    pub run: RunResult,
    pub explained: Explained,
}

/// The result of [`explore`].
#[derive(Debug, Default)]
pub struct Exploration {
    /// Paths run, one per distinct sequence of choices (`coin()` and scheduler choices).
    pub paths: usize,
    /// Runs cut short by a sleep set (`Reduction::SleepSets`); not counted in `paths`.
    pub pruned: usize,
    /// The budget that ran out before every path was run, if one did.
    pub exhausted: Option<Exhausted>,
    /// Each path's fuel limit (`Limits::fuel`).
    pub path_fuel: u64,
    /// Paths that ran out of fuel or depth.
    pub inconclusive: usize,
    /// Of the `inconclusive` paths, those that ran out of fuel.
    pub out_of_fuel: usize,
    /// The most deviations of a path run (a `true` answer that continues no `choice(n)`
    /// chain, `explore_on`).
    pub deviations: usize,
    /// The first path that ended in a violation or found an ill-formed construct.
    pub stopped: Option<Stopped>,
    /// Under `StopOn::Failure`, the first path that ended in a halt or an unwind.
    pub failed: Option<Failed>,
    /// The signal that stopped the exploration between two paths (`Watch::stop`).
    pub interrupted: Option<Interrupted>,
    /// Each distinct outcome, with the number of paths that ended in it and the choices of the
    /// first of them (replayable with [`run_path`]), in order of first appearance.
    pub outcomes: Vec<(Outcome, usize, CoinPath)>,
}

/// What an exploration a signal stopped had reached (`Exploration::interrupted`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interrupted {
    /// The signal: SIGINT (2) or SIGTERM (15) from `weir explore`'s handler.
    pub signal: i32,
    /// Fewest deviations first (`StopOn::Failure`): every path with fewer deviations than this
    /// ran, and no later path has fewer.
    pub below: Option<usize>,
    /// The checkpoints held when it stopped, and their bytes (`M::bytes`).
    pub held: (usize, usize),
}

impl Interrupted {
    /// The signal's name.
    pub fn name(&self) -> String {
        match self.signal {
            2 => "SIGINT".into(),
            15 => "SIGTERM".into(),
            s => format!("signal {s}"),
        }
    }
}

impl Exploration {
    /// Every path was run: no violation, failure or signal stopped the exploration and no
    /// budget ran out.
    pub fn exhaustive(&self) -> bool {
        self.stopped.is_none()
            && self.failed.is_none()
            && self.exhausted.is_none()
            && self.interrupted.is_none()
    }

    /// The exit code `weir explore` gives it: the stopping run's, a failed path's, 128 plus the
    /// signal that stopped it, inconclusive when a path or the budget ran out, else ok.
    pub fn exit_code(&self) -> Exit {
        match (&self.stopped, &self.interrupted) {
            (Some(s), _) => s.reason.exit_code(),
            (None, _) if self.failed.is_some() => Exit::Failed,
            (None, Some(i)) => Exit::Interrupted(128u8.saturating_add(i.signal as u8)),
            (None, None) if !self.exhaustive() || self.inconclusive > 0 => Exit::Inconclusive,
            (None, None) => Exit::Ok,
        }
    }
}

/// What `weir explore` prints: the path count, then the stopping or failed path, or each
/// outcome with its path count; when the exploration ran short (decision 4215), the budget that
/// ran out with the flag that raises it, or the signal that stopped it with how deep it got and
/// the checkpoints it held, the inconclusive paths, then the outcomes of the paths that ended in
/// one, marked partial.
impl Render for Exploration {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let interrupted = self.interrupted.as_ref().map(Interrupted::name);
        let scope = match (&self.stopped, &self.failed, self.exhausted, &interrupted) {
            (Some(s), ..) => match s.reason {
                StopReason::Violation(_) => "stopped at violation".into(),
                StopReason::IllFormed(_) => "stopped at ill-formed".into(),
            },
            (None, Some(_), ..) => "stopped at failure".into(),
            (None, None, _, Some(signal)) => format!("interrupted by {signal}"),
            (None, None, None, None) => "all".into(),
            (None, None, Some(_), None) => "budget reached".into(),
        };
        let (paths, inconclusive, pruned) = (self.paths, self.inconclusive, self.pruned);
        write!(f, "paths: {paths} ({scope}), inconclusive: {inconclusive}")?;
        if pruned > 0 {
            write!(f, ", pruned: {pruned}")?;
        }
        writeln!(f)?;
        let outcomes = |f: &mut fmt::Formatter<'_>| {
            for (o, n, _) in &self.outcomes {
                write!(f, "\n  {o}: {n} paths")?;
            }
            Ok(())
        };
        match (&self.stopped, &self.failed) {
            (Some(Stopped { coins, reason }), _) => {
                write!(f, "coin: {coins}\n{}", sm.show(reason))
            }
            (
                None,
                Some(Failed {
                    coins,
                    run,
                    explained,
                }),
            ) => {
                let (explained, run) = (sm.show(explained), sm.show(run));
                write!(f, "coin: {coins}\n{explained}\n{run}")
            }
            (None, None) if self.exhaustive() && inconclusive == 0 => {
                write!(f, "outcome: every path ends in an outcome")?;
                outcomes(f)
            }
            (None, None) => {
                let mut notes = Vec::new();
                if let Some(b) = self.exhausted {
                    notes.push(format!("budget: {b}"));
                }
                if let Some(i) = &self.interrupted {
                    let d = self.deviations;
                    let mut line = format!("depth: at most {d} deviations on a path");
                    if let Some(b) = i.below {
                        line += &format!(", every path with fewer than {b} run");
                    }
                    notes.push(line);
                    let (held, bytes) = i.held;
                    let mib = bytes.div_ceil(1 << 20);
                    notes.push(format!("checkpoints: {held} held, {mib} MiB"));
                }
                if inconclusive > 0 {
                    let mut line = format!(
                        "outcome: inconclusive ({inconclusive} of {paths} paths exhausted fuel, depth or memory, or deadlocked"
                    );
                    if self.out_of_fuel > 0 {
                        line += &format!(
                            "; {} out of fuel: per-path limit {}; raise it with `--max-fuel <n>`",
                            self.out_of_fuel, self.path_fuel
                        );
                    }
                    line.push(')');
                    notes.push(line);
                }
                write!(f, "{}", notes.join("\n"))?;
                let ended: usize = self.outcomes.iter().map(|(_, n, _)| n).sum();
                if ended > 0 {
                    write!(f, "\npartial: {ended} of {paths} paths end in an outcome")?;
                    outcomes(f)?;
                }
                Ok(())
            }
        }
    }
}

/// The budget that ended an [`explore`] before it ran every path, and its size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exhausted {
    Paths(usize),
    Fuel(u64),
    /// A sample's draws gave only paths it had drawn before, this many in a row
    /// (`Steer::Sample`).
    Sample(usize),
}

/// What `weir explore` says of it: which budget ran out, and the flag that raises it.
impl fmt::Display for Exhausted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Exhausted::Paths(n) => write!(
                f,
                "the path budget ({n} paths) ran out first; raise it with `--max-paths <n>`"
            ),
            Exhausted::Fuel(n) => write!(
                f,
                "the total fuel budget ({n} fuel over all paths) ran out first; raise it with `--total-fuel <n>`"
            ),
            Exhausted::Sample(n) => write!(
                f,
                "the sample drew only paths it had run, {n} in a row; raise `--deviations <n>`, or enumerate without `--sample`"
            ),
        }
    }
}
/// What one [`explore`] may spend before it gives up on exhausting the choices: `paths` paths,
/// and `fuel` units of fuel over all its runs (`--max-paths`, `--total-fuel`). A run, once
/// started, ends on its own `Limits` (`--max-fuel`): the fuel budget is checked between runs,
/// so the last run may overrun it by its own fuel.
/// `jobs` is how many runs go at once, each on a thread of its own: the paths, their order and
/// the result are those of one at a time (decision 4312). `checkpoint_bytes` is how many bytes
/// of copies of run state paths resume from may be held at once (`Checkpoint`, `M::bytes`; 0:
/// every path runs from the start), which change no path's run. `watch`, when given, may stop
/// the exploration between two paths and hears of its progress (`Watch`). `steer` chooses
/// which paths run, and in what order. `steps` is how the runs evaluate leaf operands
/// (`Steps`), which changes no path's run either.
#[derive(Clone, Copy, Debug)]
pub struct ExploreBudget {
    pub paths: usize,
    pub fuel: u64,
    pub jobs: usize,
    pub checkpoint_bytes: usize,
    pub watch: Option<&'static Watch>,
    pub steer: Steer,
    pub steps: crate::interp::Steps,
}

/// Which paths an exploration runs, and in what order (`ExploreBudget::steer`, `weir explore
/// --sample`, `--grow`; decisions 8600, 8604).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Steer {
    /// Every path: depth first, or fewest deviations first under `StopOn::Failure` (decision
    /// 4006), until a budget runs out.
    #[default]
    Enumerate,
    /// The default path, then paths drawn from `seed`, each with 1 to `deviations` deviations
    /// from the default path (`Sampler`), until a budget runs out, a failure under
    /// `StopOn::Failure`, or the draws give only paths already run. Without sleep sets or a
    /// walk, which read every path in order: under them the exploration enumerates.
    Sample { seed: u64, deviations: usize },
    /// As `Sample`, but by generations (`Grown`): after the first, most of a generation's
    /// paths are grown from a path an earlier one ran by one more deviation, drawn from that
    /// run's own choices after its last; at most `deviations` deviations on a path.
    Grow { seed: u64, deviations: usize },
}

impl Steer {
    /// `weir explore --sample`'s and `--grow`'s most deviations a drawn path takes when
    /// `--deviations` does not say.
    pub const DEVIATIONS: usize = 3;
}

impl ExploreBudget {
    /// `paths` paths with `SMALL`'s fuel, on one thread: the test harnesses' budget (the
    /// generator, the mutation fuzzer, the std and corpus explorations), which a program that
    /// loops must not outlast; `weir explore`'s larger default is the CLI's.
    pub fn paths(paths: usize) -> Self {
        ExploreBudget {
            paths,
            ..Self::SMALL
        }
    }

    /// The playground's: 4096 paths and 64 million fuel, a few seconds of the interpreter on
    /// the one thread a browser gives it (decision 654), and 32 MiB of checkpoints.
    pub const SMALL: ExploreBudget = ExploreBudget {
        paths: 4096,
        fuel: 64_000_000,
        jobs: 1,
        checkpoint_bytes: 32 << 20,
        watch: None,
        steer: Steer::Enumerate,
        steps: crate::interp::Steps::Fused,
    };
}

/// What `weir explore` and `weir test --explore` spend: 100 000 paths, a billion fuel and 1
/// GiB of checkpoints, on one thread unless the caller says more (`--jobs`; the CLI defaults to
/// the machine's cores). Sized for `Draws::Search(2)` over a lesson-25-sized `net_world`
/// program: the replicated counter of decision 4312 (220 lines, three servers' worth of
/// requests) runs its 8288 paths whole, in seconds over the cores of this machine (systems.md
/// §21.8).
impl Default for ExploreBudget {
    fn default() -> Self {
        ExploreBudget {
            paths: 100_000,
            fuel: 1_000_000_000,
            jobs: 1,
            checkpoint_bytes: 1 << 30,
            watch: None,
            steer: Steer::Enumerate,
            steps: crate::interp::Steps::Fused,
        }
    }
}

/// What watches an exploration from outside it (`ExploreBudget::watch`, `weir explore`'s
/// signal handler and progress line): a signal that stops it between two paths, and how often
/// it reports how far it got, to whom.
#[derive(Debug)]
pub struct Watch {
    /// The signal that asked the exploration to stop, once one did; 0 before.
    pub stop: AtomicI32,
    /// Milliseconds between two progress reports; 0 for none.
    pub every: AtomicU64,
    pub report: fn(&Progress),
}

impl Watch {
    /// The signal that asked to stop, if one did.
    pub(super) fn stopped(&self) -> Option<i32> {
        Some(self.stop.load(Ordering::Relaxed)).filter(|&s| s != 0)
    }
}

/// How far an exploration got (`Watch::report`), after a path.
#[derive(Clone, Debug)]
pub struct Progress {
    pub paths: usize,
    pub elapsed: Duration,
    /// `Exploration::deviations`.
    pub deviations: usize,
    pub inconclusive: usize,
    /// The checkpoints held, and their bytes.
    pub held: (usize, usize),
}

/// A watched exploration's clock: when it started and when it last reported to its `Watch`. The
/// clock is the watcher's, read only under one, so an exploration nobody watches (the library's
/// default, the playground's wasm engine, whose target has no clock: `Instant::now` panics
/// there) never reads it.
pub(super) struct Ticker {
    watch: &'static Watch,
    start: Instant,
    reported: Instant,
}

impl Ticker {
    #[expect(
        clippy::disallowed_methods,
        reason = "under a `Watch`, which only the CLI gives"
    )]
    pub(super) fn new(watch: &'static Watch) -> Ticker {
        let now = Instant::now();
        Ticker {
            watch,
            start: now,
            reported: now,
        }
    }

    /// Reports `progress` (given the time since the start) once the watch's interval has passed
    /// since the last report.
    #[expect(
        clippy::disallowed_methods,
        reason = "under a `Watch`, which only the CLI gives"
    )]
    pub(super) fn tick(&mut self, progress: impl FnOnce(Duration) -> Progress) {
        let every = Duration::from_millis(self.watch.every.load(Ordering::Relaxed));
        if !every.is_zero() && self.reported.elapsed() >= every {
            self.reported = Instant::now();
            (self.watch.report)(&progress(self.start.elapsed()));
        }
    }
}

/// One path an exploration ran, in the order it took them: its forced answers, every answer
/// made, its run (`None`: cut short by a sleep set) and the fuel it spent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathRecord {
    pub forced: Vec<bool>,
    pub made: Vec<bool>,
    pub run: Option<RunResult>,
    pub fuel: u64,
}

/// What an exploration's checkpoints and workers did ([`explore_recorded`]): facts it has as it
/// runs, for tests to read; `weir explore` prints none, as none changes a path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExploreCounts {
    /// Checkpoints taken.
    pub taken: usize,
    /// Paths run on from a checkpoint, not from their first step.
    pub resumed: usize,
    /// The most checkpoints held at once.
    pub peak: usize,
    /// The most bytes of checkpoints held at once, which `ExploreBudget::checkpoint_bytes`
    /// bounds.
    pub peak_bytes: usize,
    /// Trails still kept when the exploration ended: none once it ran every path, as each is
    /// released when its run's last child starts.
    pub kept: usize,
    /// Bytes of the room not given back once every checkpoint was dropped.
    pub live: usize,
    /// The fuel the runs spent, a unit per step: each path's, less what the checkpoint it
    /// resumed from had spent.
    pub fuel: u64,
    /// The runs each worker made (`ExploreBudget::jobs`; one entry, the exploration's own
    /// thread, with one job).
    pub by_worker: Vec<usize>,
}
