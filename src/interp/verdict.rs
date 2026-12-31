//! What a run answers and what it is given: the monitors and limits that end a run, its
//! `RunResult`, the per-path `Limits` and the `Host` a run's device reaches, with the host's
//! files as every path of a process first reads them (`Snapshot`). Vocabulary only: no run
//! state; `run.rs` drives a run and `explore.rs` searches over runs.

use std::collections::HashMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use crate::exit::Exit;
use crate::syntax::{Render, SourceMap, Span};

named_enum! {
    /// A dynamic property the interpreter checks; a violation names it (core.md §4).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Monitor {
        RegionLiveness => "region-liveness",
        ObjectLiveness => "object-liveness",
        Linear => "linear",
        ExplicitDrop => "explicit-drop",
        Resume => "resume",
        CleanupEscape => "cleanup-escape",
        TerminalReturn => "terminal-return",
        ForeignUnwind => "foreign-unwind",
        ReceiverLoan => "receiver-loan",
        BorrowLiveness => "borrow-liveness",
        FrozenReferent => "frozen-referent",
        ContCapture => "cont-capture",
        Migration => "migration",
        Ambient => "ambient",
        /// A function bounded by an alias did an effect the alias excludes (R-Residual,
        /// R-BoundSupply, R-NoAmbient).
        EffectRow => "effect-row",
        DataRace => "data-race",
        /// A mutex was released on another simulated thread than the one that took it: the
        /// frames holding the lock moved (R-LockEnvelope).
        LockThread => "lock-thread",
        Shape => "shape",
        Generation => "generation",
        /// An operation the checker proved in range (R-OverflowFact) went out of it.
        Fact => "fact",
        /// A raw pointer operation went wrong: access out of a freed or short allocation, a bad
        /// read, write or free, or a region released holding a value that needed destroying.
        Raw => "raw",
        /// Storage a parameter native code marks `noalias` or `noalias readonly` holds in
        /// place was accessed through it and through another route during its activation, and
        /// written by either (core.md §8.24, `alias.rs`).
        Noalias => "noalias",
        /// A value bound, returned or handed at a type holds storage outside the region the
        /// type names for it (core.md §8.25, `identity.rs`).
        RegionIdentity => "region-identity",
    }
}

impl fmt::Display for Monitor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Fuel,
    Depth,
    /// Every simulated thread is blocked: like divergence, never a violation.
    Deadlock,
    /// The run holds more than `MAX_MEMORY` live, or grows a simulated file past
    /// `MAX_FILE_BYTES`: the machine's memory, not the program's meaning, ends the run.
    Memory,
    /// A `par` width above `MAX_PAR_BRANCHES`: the machine's threads, not the program's
    /// meaning, end the run (R-Par clause 3).
    Threads,
    /// `main` names a foreign effect that has no `model` handler: the interpreter cannot run C,
    /// so nothing stands in for the linked one (W-Root clause 6).
    Model,
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Limit::Fuel => "fuel",
            Limit::Depth => "depth",
            Limit::Deadlock => "deadlock",
            Limit::Memory => "memory",
            Limit::Threads => "threads",
            Limit::Model => "no model",
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(String),
    /// A root-raised abort unwound all of `main`.
    Unwind(String),
    Halt(String),
    /// The root's `Exit.exit(code)` unwound all of `main`: the process's status (W-Root clause 4).
    Exit(u8),
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Outcome::Value(v) => write!(f, "value {v}"),
            Outcome::Unwind(r) => write!(f, "unwind {r:?}"),
            Outcome::Halt(r) => write!(f, "halt {r:?}"),
            Outcome::Exit(c) => write!(f, "exit {c}"),
        }
    }
}

/// Whose promise a violation broke: the checker's invariant, or an `unsafe` block's obligation
/// (systems.md §3.8; design decision 65). A program without `unsafe` reaches no `Unsafe` one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obligation {
    Checker,
    /// A `raw` violation, a data race on a raw slot (systems.md §4.4, U1), or a `noalias` hit
    /// through a route the user's own raw-pointer built-ins made (core.md §8.24).
    Unsafe,
}

/// A monitor that fired.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub monitor: Monitor,
    pub owes: Obligation,
    pub detail: String,
    pub trace: Vec<String>,
    /// What the root `Stdout` wrote before the monitor fired.
    pub stdout: Vec<u8>,
    /// The expression being evaluated when the monitor fired.
    pub span: Span,
}

/// A construct that is not well-formed Core W (an unresolved name, an operand of the wrong
/// shape). Only an unchecked run can reach one: the checker rejects every such program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IllFormed {
    pub what: String,
    /// The expression being evaluated when the run found it; `None` before the first (the
    /// program has no `main`).
    pub span: Option<Span>,
    pub trace: Vec<String>,
    pub stdout: Vec<u8>,
}

impl Violation {
    fn head(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Violation {
            monitor,
            detail,
            span,
            ..
        } = self;
        write!(f, "violation[{monitor}]: {detail} at {}", sm.loc(*span))
    }
}

impl IllFormed {
    fn head(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ill-formed: {}", self.what)?;
        match self.span {
            Some(span) => write!(f, " at {}", sm.loc(span)),
            None => Ok(()),
        }
    }
}

/// The result categories of core.md §4. They are never conflated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunResult {
    Outcome {
        outcome: Outcome,
        /// A root panic's halt: the point of the user's code it came from (`M::trap_site`),
        /// printed after the outcome (decision 4441).
        at: Option<Span>,
        trace: Vec<String>,
        stdout: Vec<u8>,
    },
    Violation(Violation),
    Inconclusive {
        limit: Limit,
        /// The run's fuel limit (`Limits::fuel`), which the message names when it ran out.
        fuel: u64,
        trace: Vec<String>,
        stdout: Vec<u8>,
    },
    IllFormed(IllFormed),
}

impl RunResult {
    pub fn trace(&self) -> &[String] {
        match self {
            RunResult::Outcome { trace, .. }
            | RunResult::Violation(Violation { trace, .. })
            | RunResult::Inconclusive { trace, .. }
            | RunResult::IllFormed(IllFormed { trace, .. }) => trace,
        }
    }

    /// What the root `Stdout` wrote during the run.
    pub fn stdout(&self) -> &[u8] {
        match self {
            RunResult::Outcome { stdout, .. }
            | RunResult::Violation(Violation { stdout, .. })
            | RunResult::Inconclusive { stdout, .. }
            | RunResult::IllFormed(IllFormed { stdout, .. }) => stdout,
        }
    }

    /// The exit code `weir run` gives it, the one its native binary ends with too (decision
    /// 4211): an unwind or a halt is a failure.
    pub fn exit_code(&self) -> Exit {
        match self {
            RunResult::Outcome {
                outcome: Outcome::Exit(c),
                ..
            } => Exit::Program(*c),
            RunResult::Outcome {
                outcome: Outcome::Value(_),
                ..
            } => Exit::Ok,
            RunResult::Outcome { .. } => Exit::Failed,
            RunResult::Violation(_) => Exit::Violation,
            RunResult::Inconclusive { .. } => Exit::Inconclusive,
            RunResult::IllFormed(_) => Exit::IllFormed,
        }
    }
}

/// A run's standard output, ahead of its result: a last line without its newline gets one, so
/// the result starts a line, as the native runtime prints it (`out_sep` in rt.c). Bytes that are
/// not UTF-8 show as U+FFFD.
fn write_stdout(out: &[u8], f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&String::from_utf8_lossy(out))?;
    match out.last() {
        Some(b) if *b != b'\n' => f.write_str("\n"),
        _ => Ok(()),
    }
}

/// The run's line with no compiled route, as for `weir run --unchecked`, whose program a build
/// may refuse.
impl Render for RunResult {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.render_ran(sm, f, None)
    }
}

/// A run with `.1`, the command that runs its program compiled, with no fuel, which its line
/// names when it ran out: `weir build -O` for a checked `weir run`, `weir test --native` for a
/// test, none for an unchecked run.
pub struct Compiled<'r>(pub &'r RunResult, pub Option<&'static str>);

impl Render for Compiled<'_> {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.render_ran(sm, f, self.1)
    }
}

impl RunResult {
    /// The run's stdout, its result and its trace; `compiled`, when given, the command a run out
    /// of fuel names to run the program natively.
    fn render_ran(
        &self,
        sm: &SourceMap,
        f: &mut fmt::Formatter<'_>,
        compiled: Option<&str>,
    ) -> fmt::Result {
        write_stdout(self.stdout(), f)?;
        match self {
            RunResult::Outcome { outcome, at, .. } => {
                write!(f, "outcome: {outcome}")?;
                if let Some(at) = at {
                    write!(f, " at {}", sm.site(*at))?;
                }
            }
            RunResult::Violation(v) => v.head(sm, f)?,
            RunResult::Inconclusive {
                limit: Limit::Deadlock,
                ..
            } => write!(f, "outcome: inconclusive (deadlock)")?,
            RunResult::Inconclusive {
                limit: Limit::Model,
                ..
            } => write!(
                f,
                "outcome: inconclusive (no model: `main` names a foreign effect with no `model` handler, and the interpreter runs no C)"
            )?,
            RunResult::Inconclusive {
                limit: Limit::Fuel,
                fuel,
                ..
            } => {
                write!(
                    f,
                    "outcome: inconclusive (fuel limit exhausted: per-run limit {fuel}; raise it with `--max-fuel <n>`"
                )?;
                if let Some(c) = compiled {
                    write!(f, ", or run it compiled, with no fuel: `{c}`")?;
                }
                f.write_str(")")?
            }
            RunResult::Inconclusive { limit, .. } => {
                write!(f, "outcome: inconclusive ({limit} limit exhausted)")?
            }
            RunResult::IllFormed(i) => i.head(sm, f)?,
        }
        write!(f, "\ntrace: {}", self.trace().join(", "))
    }
}

/// Why [`explore`](super::explore()) stopped before running out of paths: a path ended in a
/// violation or found an ill-formed construct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StopReason {
    Violation(Violation),
    IllFormed(IllFormed),
}

impl From<StopReason> for RunResult {
    fn from(r: StopReason) -> Self {
        match r {
            StopReason::Violation(v) => RunResult::Violation(v),
            StopReason::IllFormed(i) => RunResult::IllFormed(i),
        }
    }
}

impl StopReason {
    pub fn trace(&self) -> &[String] {
        match self {
            StopReason::Violation(Violation { trace, .. })
            | StopReason::IllFormed(IllFormed { trace, .. }) => trace,
        }
    }

    /// The exit code of the run that stopped: [`RunResult::exit_code`]'s.
    pub fn exit_code(&self) -> Exit {
        match self {
            StopReason::Violation(_) => Exit::Violation,
            StopReason::IllFormed(_) => Exit::IllFormed,
        }
    }
}

/// As [`RunResult`]'s render.
impl Render for StopReason {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StopReason::Violation(v) => {
                write_stdout(&v.stdout, f)?;
                v.head(sm, f)?
            }
            StopReason::IllFormed(i) => {
                write_stdout(&i.stdout, f)?;
                i.head(sm, f)?
            }
        }
        write!(f, "\ntrace: {}", self.trace().join(", "))
    }
}

/// A choice whose rare answer a path may take only so many times (`Limits::per_path`; a
/// `Choice` names its own, `Choice::budget`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rare {
    /// Preemptions: switches between runnable simulated threads that the running one did not
    /// force by blocking or finishing (context bounding, after CHESS).
    Preempt,
    /// Device completions out of the device's order (delay bounding, after Emmi, Qadeer and
    /// Rakamarić, POPL 2011): `slot_reap` otherwise completes the earliest deadline or, by a free
    /// `device-oldest` choice, the oldest op (core.md §4 *Device clock*).
    Reorder,
    /// I/O failures `device-fault` choices inject (`--io-faults`).
    IoFaults,
    /// Byte ops that move one byte of their count (a short count, `Choice::Short`).
    Short,
    /// `sys_try`s that answer `None` for an enabled op, as a kernel answers `EAGAIN` on a full
    /// send buffer (`Choice::WouldBlock`).
    WouldBlock,
    /// Weak-memory deviations: an atomic load reading a store older than the latest
    /// (`Choice::StaleRead`), a store placed before a later one (`Choice::StoreOrder`).
    Weak,
}

impl Rare {
    const N: usize = Rare::Weak as usize + 1;
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub fuel: u64,
    /// Bound on nested calls, measured in frames.
    pub depth: u32,
    /// What one path may spend of each `Rare` choice, indexed by it.
    pub per_path: [u32; Rare::N],
    /// The host the run's device reaches (systems.md §11.13); `None`, the simulated world: an
    /// empty file tree and no environment.
    pub world: Option<&'static Host>,
    /// The program's arguments, after its name, in either world: input the run was given, as
    /// deterministic as its source (decision 5398).
    pub args: &'static [Vec<u8>],
    /// The features the root's `Cpu` answers present (systems.md §18.4): `WEIR_CPU`'s set, every
    /// feature when it is unset, so every path of a run takes one branch of a feature test.
    pub cpu: crate::prelude::CpuSet,
}

/// What `weir run`, `weir explore` and `weir test` give the interpreter of the process they run
/// in: the program's environment (the root's `Env`), the working directory, beneath which
/// `op_cwd` and its descendants reach the host's file system, and the directories handed to it
/// by name (`--dir`), which `op_preopen` opens.
#[derive(Debug, Default)]
pub struct Host {
    pub vars: Vec<(Vec<u8>, Vec<u8>)>,
    /// The program's name `Env.program` answers: the entry's source path as the command line
    /// wrote it (systems.md §27.8).
    pub program: Vec<u8>,
    pub cwd: std::path::PathBuf,
    /// The preopened directories (R-Path clause 3), `--dir`'s and then the directory parts of
    /// the paths the arguments name: each name and the absolute host path it names, names
    /// distinct.
    pub dirs: Vec<(Vec<u8>, std::path::PathBuf)>,
    /// The directory parts the arguments name that are no directory: handed, and `ENOENT`.
    pub missing: Vec<Vec<u8>>,
    /// `None`: the run's file ops reach the host's files themselves (`weir run`, one path with
    /// real effects). `Some`: they reach an overlay over this snapshot of them, so every path
    /// starts from the same files and none writes the host (`weir explore`, `weir test`).
    pub overlay: Option<Snapshot>,
}

impl Limits {
    /// `weir run`'s fuel, one path run to its end: tens of seconds of the interpreter before the
    /// run is called inconclusive, where `DEFAULT`'s million, sized for the many paths of `weir
    /// explore` and `weir test` and for the playground, stopped correct programs in a fifth of a
    /// second (a 200 000-iteration loop). Measured at `b598c14a9`'s release build, one core: a
    /// counting loop, a `Buf` push loop and a recursive `fib` spend it in 30, 36 and 25 s.
    pub const RUN_FUEL: u64 = 100_000_000;

    pub const DEFAULT: Limits = Limits {
        fuel: 1_000_000,
        depth: 2_000,
        per_path: [0; Rare::N],
        world: None,
        args: &[],
        cpu: crate::prelude::CpuSet::ALL,
    }
    .with(Rare::Preempt, 2)
    .with(Rare::Reorder, 2)
    .with(Rare::Short, 1)
    .with(Rare::WouldBlock, 1);

    /// These limits with `n` of rare choice `r` per path.
    pub const fn with(mut self, r: Rare, n: u32) -> Self {
        self.per_path[r as usize] = n;
        self
    }
}

impl Default for Limits {
    fn default() -> Self {
        Limits::DEFAULT
    }
}

/// What a host directory's listing found an entry to be, not following a link. Anything else
/// (a FIFO, a socket, a device) is a `File` whose bytes are what reading it gives.
#[derive(Debug)]
pub(super) enum Kind {
    Dir,
    File,
    Link(Vec<u8>),
}

/// The host's files as `weir explore` and `weir test` first read them (systems.md §11.13): one
/// per process, shared by every path, each directory listed and each file read at most once,
/// so every path starts from the same file system even if the host changes during the run.
/// Read lazily: the working directory may be a whole home directory, of which a program reads
/// a few files. A failed read is kept too, and answers its errno to every path.
#[derive(Debug, Default)]
pub struct Snapshot(Mutex<Frozen>);

/// A metadata record's values (systems.md §27.3), written as `StatField` lays them out
/// (`files/meta.rs`, which makes and encodes them).
#[derive(Clone, Debug)]
pub(super) struct Stat {
    pub(super) mode: u32,
    pub(super) nlink: u32,
    pub(super) uid: u32,
    pub(super) gid: u32,
    pub(super) blksize: u32,
    pub(super) ino: u64,
    pub(super) size: u64,
    pub(super) blocks: u64,
    pub(super) dev: u64,
    pub(super) rdev: u64,
    /// Access, modification, status change and birth, in nanoseconds since 1970.
    pub(super) times: [i64; 4],
    pub(super) mask: u32,
}

/// A directory's entries: each name, what it is and its record (`lstat`'s).
pub(super) type Listing = Result<Arc<[(Vec<u8>, Kind, Stat)]>, i64>;

#[derive(Debug, Default)]
struct Frozen {
    dirs: HashMap<PathBuf, Listing>,
    files: HashMap<PathBuf, Result<Arc<[u8]>, i64>>,
    /// The records of the directories a run starts at (the working directory, the preopens).
    stats: HashMap<PathBuf, Result<Stat, i64>>,
}

impl Snapshot {
    fn frozen(&self) -> std::sync::MutexGuard<'_, Frozen> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The entries of host directory `p`, unsorted, as `read` lists them the first time.
    pub(super) fn listing(&self, p: &Path, read: impl FnOnce(&Path) -> Listing) -> Listing {
        let mut f = self.frozen();
        (f.dirs.entry(p.to_path_buf()))
            .or_insert_with(|| read(p))
            .clone()
    }

    /// The bytes of host file `p`, as `read` reads them the first time.
    pub(super) fn bytes(
        &self,
        p: &Path,
        read: impl FnOnce(&Path) -> Result<Arc<[u8]>, i64>,
    ) -> Result<Arc<[u8]>, i64> {
        let mut f = self.frozen();
        (f.files.entry(p.to_path_buf()))
            .or_insert_with(|| read(p))
            .clone()
    }

    /// The record of host directory `p`, as `read` reads it the first time.
    pub(super) fn stat(
        &self,
        p: &Path,
        read: impl FnOnce(&Path) -> Result<Stat, i64>,
    ) -> Result<Stat, i64> {
        let mut f = self.frozen();
        (f.stats.entry(p.to_path_buf()))
            .or_insert_with(|| read(p))
            .clone()
    }
}
