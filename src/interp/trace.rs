//! The step trace of a traced run (`run_path` given a sink): the machine events it observes.

use std::fmt;

use super::{Limit, Monitor, Outcome, Rare};
use crate::coins::Space;
use crate::syntax::{Kind, RegionClass, Render, SourceMap, Span};

/// A function-like frame of the machine, as named in a [`Step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame<'a> {
    /// A function, closure (`<closure>`) or extern body.
    Fn(&'a str),
    /// A handler clause of instance `inst`, with the clause's declared kind.
    Clause {
        inst: usize,
        handler: &'a str,
        op: &'a str,
        kind: Kind,
    },
    /// The user destructor of object `obj`.
    Drop { obj: usize, ty: &'a str },
    /// The `finally` block of instance `inst`.
    Finally { inst: usize, handler: &'a str },
}

impl fmt::Display for Frame<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Frame::Fn(name) => write!(f, "fn {name}"),
            Frame::Clause {
                inst,
                handler,
                op,
                kind,
            } => write!(f, "clause {handler}.{op} h{inst} [{kind}]"),
            Frame::Drop { obj, ty } => write!(f, "drop {ty} o{obj}"),
            Frame::Finally { inst, handler } => write!(f, "finally {handler} h{inst}"),
        }
    }
}

/// Which choice point answered a [`StepKind::Choice`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Coin,
    /// One answer of a `choice(n)` chain (`M::choose_below`).
    Arm,
    /// A prelude executor cancels a `once` suspension.
    ExecutorCancel,
    /// A running simulated thread is preempted for another runnable one.
    Preempt,
    /// A blocked or finished simulated thread hands over to one of several runnable ones.
    Schedule,
    /// `slot_reap` completes one of several in-flight device ops.
    Device,
    /// Once per path, at the first `slot_reap` whose oldest enabled op is not the one with the
    /// earliest deadline: the device completes the oldest first from then on, as a real device
    /// does below its timer resolution (§4 *Device clock*). Free.
    DeviceOldest,
    /// A cancel request on a `once` in-flight op: the device picks the request or the completion.
    DeviceCancel,
    /// An injected I/O error for a faultable device op (`--io-faults`).
    DeviceFault,
    /// A byte op of `Rare::Short` may move one byte of its requested count.
    Short,
    /// A `sys_try` of `Rare::WouldBlock` answers `None` for an enabled op.
    WouldBlock,
    /// A searched world's task pauses after an atomic operation or a critical section while the
    /// other tasks ready at its time run (systems.md §21.17); its answers are an index space of
    /// their own (`CoinPath::pauses`).
    Pause,
    /// An atomic load reads a store older than the latest, one its strand does not know to be
    /// overwritten (core.md §4 *Weak memory*).
    StaleRead,
    /// An atomic store takes its place in the cell's modification order before a later store
    /// its strand does not know.
    StoreOrder,
    /// A `stale-read` or `store-order` choice goes one store further back: free, as a
    /// `choice(n)` chain's continuation is.
    Older,
}

impl Choice {
    /// The index space of its answers (`CoinPath`).
    pub const fn space(self) -> Space {
        match self {
            Choice::Pause => Space::Pauses,
            Choice::StaleRead | Choice::StoreOrder | Choice::Older => Space::Weak,
            _ => Space::Coins,
        }
    }

    /// The per-path budget whose one unit a `true` answer spends, if any (`M::choose`).
    pub const fn budget(self) -> Option<Rare> {
        Some(match self {
            Choice::Preempt => Rare::Preempt,
            Choice::Device => Rare::Reorder,
            Choice::DeviceFault => Rare::IoFaults,
            Choice::Short => Rare::Short,
            Choice::WouldBlock => Rare::WouldBlock,
            Choice::StaleRead | Choice::StoreOrder => Rare::Weak,
            Choice::Coin | Choice::Arm | Choice::Older => return None,
            // The world's budget pays for a pause: `Searched.rare`, in the clause it runs.
            Choice::ExecutorCancel
            | Choice::Schedule
            | Choice::DeviceOldest
            | Choice::DeviceCancel
            | Choice::Pause => {
                return None;
            }
        })
    }
}

impl fmt::Display for Choice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Choice::Coin => "coin",
            Choice::Arm => "choice",
            Choice::ExecutorCancel => "executor-cancel",
            Choice::Preempt => "preempt",
            Choice::Schedule => "schedule",
            Choice::Device => "device",
            Choice::DeviceOldest => "device-oldest",
            Choice::DeviceCancel => "device-cancel",
            Choice::DeviceFault => "device-fault",
            Choice::Short => "short-count",
            Choice::WouldBlock => "would-block",
            Choice::Pause => "atomic-preempt",
            Choice::StaleRead => "stale-read",
            Choice::StoreOrder => "store-order",
            Choice::Older => "older",
        })
    }
}

/// One machine event. Ids (`inst`, `cont`, `region`, `obj`, `queue`, threads) index the run's
/// state in creation order, so they are the same in every run of the same path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepKind<'a> {
    /// A frame is entered; `Step::depth` counts the frames enclosing it.
    Enter(Frame<'a>),
    Return(Frame<'a>),
    /// An unwind passes through a frame without running it to completion.
    Unwound(Frame<'a>),
    /// An op is performed on instance `inst`; `kind` is the handler's declared kind of the op.
    Perform {
        inst: usize,
        handler: &'a str,
        effect: &'a str,
        op: &'a str,
        kind: Option<Kind>,
    },
    /// A suspension moves `frames` frames, down to the delimiter of `inst`, into `cont`.
    Capture {
        cont: usize,
        inst: usize,
        frames: usize,
    },
    Resume {
        cont: usize,
        inst: usize,
    },
    Cancel {
        cont: usize,
        inst: usize,
    },
    /// `push` onto a queue; `cont` when the value is a continuation.
    Push {
        queue: usize,
        cont: Option<usize>,
    },
    Pop {
        queue: usize,
        cont: Option<usize>,
    },
    /// An abort starts unwinding towards the delimiter of `target`.
    Abort {
        payload: &'a str,
        target: usize,
        handler: &'a str,
    },
    /// An `on_abort` guard runs while unwinding; `consumer` for a canonical guard.
    Guard {
        consumer: Option<&'a str>,
    },
    /// A guard or `finally` run as cleanup finished; the pending abort continues.
    CleanupDone {
        payload: &'a str,
        target: usize,
    },
    /// An unwind reached its target.
    Caught {
        payload: &'a str,
        target: usize,
        handler: &'a str,
    },
    /// A handler instance becomes active (`with`, a root capability of `main`).
    Install {
        inst: usize,
        handler: &'a str,
        effect: &'a str,
    },
    Uninstall {
        inst: usize,
        handler: &'a str,
    },
    /// A region is created; `class` is `None` for an allocator handler's own region.
    RegionNew {
        region: usize,
        class: Option<RegionClass>,
    },
    RegionRelease {
        region: usize,
    },
    Alloc {
        obj: usize,
        ty: &'a str,
        region: usize,
    },
    /// A box's storage is reclaimed through `free`.
    Free {
        obj: usize,
        ty: &'a str,
        region: usize,
    },
    /// `destroy` (or drop glue) of an object starts.
    Destroy {
        obj: usize,
        ty: &'a str,
    },
    /// `forget`/`discard` gives up an object without destroying it.
    Leak {
        obj: usize,
        ty: &'a str,
    },
    /// The end of a run that did not halt: the heap still holds `blocks` allocations, boxes
    /// given up, handed to the root or left in an `Rc` cycle and raw allocations never freed.
    /// A run that frees everything has no such step.
    Unfreed {
        blocks: usize,
    },
    Thread {
        from: u32,
        to: u32,
    },
    /// Choice number `index` of its index space (0-based, as in the run's `CoinPath`): among
    /// the pause points for a `Pause`, else among the other choices; answered `value`.
    Choice {
        index: usize,
        what: Choice,
        value: bool,
    },
    /// An entry is appended to the outcome trace (an `event(..)`, a `Signal` store, a `Stderr`
    /// write, a fatal's message) by `strand`, whose vector clock was `clock`: it happens before a
    /// later entry whose clock has `clock[strand]` or more there.
    Event {
        text: &'a str,
        strand: usize,
        clock: &'a [u64],
    },
    /// The last step of a run that ended in an outcome.
    Outcome(&'a Outcome),
    /// The last step of an inconclusive run.
    Inconclusive(Limit),
    /// The last step of a run that ended in a violation.
    Violation {
        monitor: Monitor,
        detail: &'a str,
    },
    /// The last step of a run that reached an ill-formed construct.
    IllFormed(&'a str),
}

impl fmt::Display for StepKind<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let k = |c: &Option<usize>| c.map_or_else(|| "value".to_string(), |c| format!("k{c}"));
        match self {
            StepKind::Enter(fr) => write!(f, "enter {fr}"),
            StepKind::Return(fr) => write!(f, "return {fr}"),
            StepKind::Unwound(fr) => write!(f, "unwind-through {fr}"),
            StepKind::Perform {
                inst,
                handler,
                effect,
                op,
                kind,
            } => {
                write!(f, "perform {effect}.{op} -> h{inst} {handler}")?;
                match kind {
                    Some(kind) => write!(f, " [{kind}]"),
                    None => Ok(()),
                }
            }
            StepKind::Capture { cont, inst, frames } => {
                write!(f, "capture k{cont} up to h{inst} ({frames} frames)")
            }
            StepKind::Resume { cont, inst } => write!(f, "resume k{cont} (h{inst})"),
            StepKind::Cancel { cont, inst } => write!(f, "cancel k{cont} (h{inst})"),
            StepKind::Push { queue, cont } => write!(f, "push q{queue} {}", k(cont)),
            StepKind::Pop { queue, cont } => write!(f, "pop q{queue} {}", k(cont)),
            StepKind::Abort {
                payload,
                target,
                handler,
            } => write!(f, "abort `{payload}` -> h{target} {handler}"),
            StepKind::Guard { consumer: None } => f.write_str("on_abort guard"),
            StepKind::Guard { consumer: Some(c) } => write!(f, "on_abort guard {c}"),
            StepKind::CleanupDone { payload, target } => {
                write!(f, "cleanup done; abort `{payload}` -> h{target} continues")
            }
            StepKind::Caught {
                payload,
                target,
                handler,
            } => write!(f, "caught `{payload}` at h{target} {handler}"),
            StepKind::Install {
                inst,
                handler,
                effect,
            } => write!(f, "install h{inst} {handler}: {effect}"),
            StepKind::Uninstall { inst, handler } => write!(f, "uninstall h{inst} {handler}"),
            StepKind::RegionNew {
                region,
                class: Some(c),
            } => write!(f, "region r{region} new {c}"),
            StepKind::RegionNew {
                region,
                class: None,
            } => write!(f, "region r{region} new handler-owned"),
            StepKind::RegionRelease { region } => write!(f, "region r{region} released"),
            StepKind::Alloc { obj, ty, region } => write!(f, "alloc o{obj} {ty} in r{region}"),
            StepKind::Free { obj, ty, region } => write!(f, "free o{obj} {ty} in r{region}"),
            StepKind::Destroy { obj, ty } => write!(f, "destroy o{obj} {ty}"),
            StepKind::Leak { obj, ty } => write!(f, "leak o{obj} {ty}"),
            StepKind::Unfreed { blocks } => write!(f, "unfreed: {blocks} heap allocations"),
            StepKind::Thread { from, to } => write!(f, "thread t{from} -> t{to}"),
            StepKind::Choice { index, what, value } => {
                let p = what.space().prefix();
                write!(f, "choice #{p}{index} {what} = {value}")
            }
            StepKind::Event { text, .. } => write!(f, "event {text:?}"),
            StepKind::Outcome(o) => write!(f, "outcome {o}"),
            StepKind::Inconclusive(l) => write!(f, "inconclusive {l}"),
            StepKind::Violation { monitor, detail } => write!(f, "violation[{monitor}]: {detail}"),
            StepKind::IllFormed(what) => write!(f, "ill-formed: {what}"),
        }
    }
}

/// One event of a traced run (see [`super::run_path`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step<'a> {
    /// 1-based position of the step in the run.
    pub n: u64,
    /// The expression evaluated last when the step happened.
    pub span: Span,
    /// Enclosing functions, clauses, drop glue, `finally` blocks and tasks.
    pub depth: usize,
    pub thread: u32,
    pub kind: StepKind<'a>,
}

/// Indentation stops growing here so runaway recursion keeps lines readable.
const MAX_INDENT: usize = 32;

impl Render for Step<'_> {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The entry file is unnamed; a module file is named as diagnostics name it.
        let loc = sm.site(self.span);
        let indent = 2 * self.depth.min(MAX_INDENT);
        write!(f, "{:>5} {loc:<16} {:indent$}{}", self.n, "", self.kind)?;
        if let StepKind::Enter(_) | StepKind::Return(_) | StepKind::Unwound(_) = self.kind {
            write!(f, " @{}", self.depth)?;
        }
        Ok(())
    }
}
