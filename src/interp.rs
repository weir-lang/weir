//! The Core W reference interpreter: an explicit-continuation machine with dynamic monitors.
//!
//! The frame stack `k` is data, so a continuation is a slice of it. Capturing moves the frames
//! from the perform site down to the handler's delimiter into a `Cont`; resuming pushes them
//! back. Environments are persistent lists and locals live in a cell arena, so captured frames
//! keep their bindings. Continuations are one-shot.

use std::collections::{HashSet, VecDeque};
use std::fmt;
// The values' shared payloads (strings, places, closures, environments) are counted
// atomically: a run's checkpoint moves between `explore`'s workers (explore.rs `Shelf`), and
// the copy and the run it was taken from share them. Named `Rc` as the interpreter has always
// used them; nothing behind one is mutable (no `Cell` in a value).
use std::sync::Arc as Rc;

use crate::check::{CanonCap, Index, ReflField, ReflVariant, Role};
use crate::conform::{Edge, Node, Walk};
use crate::por::{
    Arena, ArenaSlot, Chunked, Continue, Field, IdMap, Key, Loc, Log, Owns, Parts, Queue, Res,
    Sleep, Total, Tracked, heap,
};
use crate::prelude::{self, Feature, RootHandler};
use crate::syntax::*;

/// Reports a step to the sink; without one, `$kind` is not evaluated.
macro_rules! step {
    ($m:expr, $kind:expr) => {
        if $m.sink.is_some() {
            let kind = $kind;
            $m.emit(kind);
        }
    };
}

/// Reports a run-order edge to the walk (`crate::conform`); without one, nothing is evaluated.
macro_rules! walk {
    ($m:expr, $step:expr) => {
        if $m.walk.is_some() {
            let step = $step;
            $m.walked(step);
        }
    };
}

/// The `Value` variants that copy by bits and own nothing an ownership or field walk follows:
/// an exhaustive match names them together, so a new variant must choose its side.
macro_rules! plain {
    () => {
        Value::Unit
            | Value::Int(_)
            | Value::Bool(_)
            | Value::Char(_)
            | Value::Str(_)
            | Value::Ref(..)
            | Value::Closure(_)
            | Value::Waker(..)
            | Value::Fixed(..)
            | Value::Float(..)
            | Value::Simd(..)
            | Value::Mask(..)
            | Value::Gen(..)
    };
}

mod alias;
mod arith;
mod array;
mod builtin;
mod bytes;
mod child;
mod constant;
mod desc;
mod device;
mod drop;
mod env;
mod eval;
mod explain;
mod explore;
mod files;
mod frames;
mod identity;
mod mem;
mod nest;
mod object;
mod pause;
mod place;
mod race;
mod raw;
mod region;
mod row;
mod run;
mod sched;
mod shared;
mod simd;
mod slots;
mod statics;
mod storage;
mod sync;
mod trace;
mod vals;
mod verdict;
mod walk;
mod weak;

use crate::coins::Space;
pub(crate) use constant::eval_const;
use desc::{Desc, Finish, InFlight, OpenFile};
use device::{Blocked, SysCall, device_operand};
use drop::{DropCaps, RcDrop, SelfField, destroy_caps};
use env::*;
pub use explain::{Deviation, Explained};
pub use explore::terms::{
    Exhausted, Exploration, ExploreBudget, ExploreCounts, Failed, Interrupted, PathRecord,
    Progress, Steer, StopOn, Stopped, Watch,
};
pub use explore::{checkpoint_copies, explore, explore_on, explore_recorded};
use files::FsNode;
use mem::*;
use nest::{Framed, Freed, Got, Leased, Nest, Owed, Owing, Pooled, RefOf, Suspension, Took};
use object::*;
use pause::After;
use place::*;
use race::{Acc, Clock, Hb, Resumed, Run, Shadow};
use row::Bounded;
use run::{Answers, Setup};
pub use run::{Forced, explain_path, run, run_path};
use sched::{ParGroup, Sim, SimState};
use shared::Shared;
use slots::{SlotState, SlotTable, TimerEnd};
pub use trace::{Choice, Frame, Step, StepKind};
use vals::{Ids, Vals};
pub use verdict::{
    Compiled, Host, IllFormed, Limit, Limits, Monitor, Obligation, Outcome, Rare, RunResult,
    Snapshot, StopReason, Violation,
};
use walk::{Crossing, Site, Sites};
use weak::AtomicCell;

/// The most branches one `par` runs, as many as the native runtime's device workers
/// (`WEIR_DEV_MAX_WORKERS`); `weir run` and `weir explore` simulate a width up to it as that
/// many threads, and a wider `par` ends the run `inconclusive` there and natively alike.
pub const MAX_PAR_BRANCHES: i64 = 256;

/// What a run may hold live, in the interpreter's own count (`Limit::Memory`): an `Array[n] u8`
/// counts `n`, an object and each of its fields `SLOT_BYTES`, and a raw allocation its slots'
/// bytes, its element's size each, as natively. Storage that ends (a dropped value, a destroyed
/// object, a released region, `free_raw`) gives its count back, so only what is live counts.
/// The count is fixed by the interpreter, never the host's memory, so whether a run exhausts it
/// is a function of the program (R-Comptime clause 5).
pub const MAX_MEMORY: usize = 1 << 28;

/// What one value slot counts against `MAX_MEMORY`.
const SLOT_BYTES: usize = 16;

/// The bytes an operation may allocate, zero or copy per unit of fuel beyond its step
/// (`M::pay_bytes`), as a fork pays per clock entry it copies: a megabyte costs 128 units.
const BYTES_PER_FUEL: usize = 8192;

/// The fuel a cancellable run holds in hand between two reads of its `cancel` (`M::pay`): tens of
/// milliseconds of the interpreter, so a cancelled `const` evaluation stops about that soon.
const POLL_FUEL: u64 = 65_536;

/// `fuel` as a cancellable run holds it: in hand, at most `POLL_FUEL`, and in reserve.
fn hand_of(fuel: u64) -> (u64, u64) {
    let hand = fuel.min(POLL_FUEL);
    (hand, fuel - hand)
}

/// What a failed bounds check panics with (`trigger_bounds`); messages are static, so native code
/// states the same text.
const OOB: &str = "index out of bounds";

// ---------------------------------------------------------------- runtime state

type Id = usize;
type Thread = u32;
const HEAP_REGION: Id = 0;

#[derive(Clone)]
enum Value<'p> {
    Unit,
    Int(i64),
    Bool(bool),
    /// A `char`: Rust's own type holds exactly the scalar values (R-Char).
    Char(char),
    Str(Rc<str>),
    /// An owned struct, inline or boxed.
    Obj(Id),
    /// `&T`, `&mut T` or `Ref[r] T`.
    Ref(Rc<Place<'p>>, Access),
    Rc(Id),
    Closure(Shared<Closure<'p>>),
    Cont(Id),
    Queue(Id),
    Owner(Id),
    /// A key of slot `.1` of table `.0`.
    Waker(Id, usize),
    /// Group `.1` of table `.0` (R-Device clause 15).
    Group(Id, u32),
    Atomic(Id),
    Mutex(Id),
    Slots(Id),
    Fixed(IntTy, i128),
    /// An `f32` or `f64`, by its bits (`f32`'s the low 32; `float`).
    Float(FloatTy, u64),
    /// A `Simd[n] T`: its lanes, an integer's value or a float's bits (`float`).
    Simd(Lane, Rc<[i128]>),
    /// A `Mask[n] T`: one boolean per lane.
    Mask(Lane, Rc<[bool]>),
    /// `Gen[r] T`: `(region, slot, generation)`.
    Gen(Id, u32, u32),
    /// A descriptor of the simulated device: an index into the run's `fds`.
    Fd(usize),
    /// A pointer to slot `index` of raw allocation `alloc` (an index into `M::raw`), with the
    /// mark bits `tag` set in its low address bits (`ptr_tag`, R-Provenance clause 3). `past`:
    /// read past a handle (`place::Zone::is_past`), loaded from an `Atomic`, or taken from a
    /// view that was, so a borrow made from it (`ptr_ref`, `ptr_slice`) is made past one and
    /// freezes nothing (frozen-referent); `ptr_offset` and `ptr_tag` keep it. `via`: the
    /// `noalias` tag of the view `slice_ptr` took it from (`Place::via`), which a borrow made
    /// from it (`ptr_ref`, `ptr_mut`, `ptr_slice`) keeps, so it is based on what the view was;
    /// `alias::UNKNOWN` for every other pointer (core.md §8.24).
    Ptr {
        alloc: Id,
        index: usize,
        tag: usize,
        past: bool,
        via: u64,
    },
    /// A storage block (`Mem[r]`): `size` bytes from slot `index` of storage block `alloc`, as
    /// its producer vouched (decision 668).
    Mem {
        alloc: Id,
        index: usize,
        size: usize,
    },
    /// A local or field declared `T` with no value yet (`let x: T = uninit;`, R-Init): its type.
    Uninit(Rc<Ty>),
}

impl Value<'_> {
    /// A number, a `Bool`, a `char` or `()`: copied by its bits, owning and naming nothing, so
    /// reading, overwriting or dropping one touches no monitor but the data-race and `noalias`
    /// ones, which see where it is held.
    fn scalar(&self) -> bool {
        matches!(
            self,
            Value::Unit
                | Value::Int(..)
                | Value::Bool(..)
                | Value::Char(..)
                | Value::Fixed(..)
                | Value::Float(..)
        )
    }
}

#[derive(Clone)]
struct Closure<'p> {
    caps: &'p [CapParam],
    params: &'p [Param],
    body: &'p Block,
    /// Its literal's `for<r: region>` binders and written result type, which
    /// `region-identity` reads at each call.
    rparams: &'p [String],
    ret: &'p Ty,
    env: Env<'p>,
    /// In a walked run, the outermost block activation of the activation whose code its
    /// literal is (`M::activation_scope`): the one it was evaluated in, or, in the body of a
    /// closure called as a callee, that closure's; `None` for a `dyn` box's.
    made_in: Option<Id>,
    /// A `held` argument's `move(…)` list (R-Held clause 4), when it has one.
    held: Option<Held<'p>>,
    /// Made by an extern's foreign code (`M::in_foreign`): its calls run as that code.
    foreign: bool,
    /// The envelopes it was handed as (`row::Envelope`): each call is an extent they bound.
    envelope: Option<Rc<row::Envelope<'p>>>,
}

/// The cells a `held` argument's `move(…)` list moved the values into, with their entries
/// (R-Held clause 4): the task's own, ended where its body returns or, if it is cancelled before
/// it starts, after the entries' guards ran (clause 9); `lit` is the literal's entry in
/// `M::helds`, which says what owns them, and `at` the literal.
#[derive(Clone)]
struct Held<'p> {
    lit: Id,
    at: &'p Expr,
    cells: Rc<[(Id, &'p Moved)]>,
}

/// What owns a `held` literal's moved cells (`M::helds`): run state a checkpoint copies, never a
/// count of the closure's handles, which a checkpoint's clone changes (`Shared`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Moves {
    /// The literal: the first of its handles dropped gives them up (R-Held clause 1).
    Literal,
    /// A task `task(f)` made of it: its start's call ends them where the body returns, its
    /// cancel before it starts after their guards (clause 9).
    Task,
    /// A call took them, or a drop or a cancel ended them.
    Spent,
}

#[derive(Clone)]
enum InstKind<'p> {
    Root(&'static RootHandler),
    User {
        decl: &'p HandlerDecl,
        /// The clause environment: capabilities, type arguments and `self`.
        env: Env<'p>,
    },
    /// `r.alloc` / `r.free` of a region owner.
    Region(Id),
}

#[derive(Clone)]
struct Inst<'p> {
    kind: InstKind<'p>,
    effect: &'p str,
    /// `effect`'s role, so a role check needs no name.
    role: Role,
    /// The instance of `effect` it handles, regions erased (`cap_by_effect`).
    args: Vec<Ty>,
    active: bool,
    fields: Vec<(&'p str, Option<Value<'p>>)>,
    /// The write stamp of each field's last write (frozen-referent, `M::stamp_write`).
    stamps: Vec<u64>,
    /// An exclusive clause holds the receiver loan.
    loan: bool,
    region: Option<Id>,
    owns_region: bool,
    /// Creator thread of an exclusive-receiver instance: its token is affine (R-ShareCap).
    thread: Option<Thread>,
    /// The `with` that installed it, the site of its `finally` and of a `raise` clause it runs
    /// at its delimiter.
    with: Option<&'p Expr>,
    /// The bounded activations on the stack when it was made (`row.rs`): an op on it is
    /// handled inside them.
    within: Vec<u32>,
    /// The root's model of a foreign effect: the linked handler's row (its effects and ground
    /// atoms), which each op on it is charged besides its own atom (`row.rs`), as the checker's
    /// signature for it holds.
    stands_for: (Vec<&'p str>, crate::syntax::Ground),
    /// Installed as a canonical capability (`canon E<τ̄>`): its clauses are R-Canon clause 7's
    /// extents (`row.rs`).
    canon: bool,
}

impl<'p> Inst<'p> {
    /// An active instance holding `fields`, serving no region.
    fn new(
        kind: InstKind<'p>,
        effect: &'p str,
        role: Role,
        args: Vec<Ty>,
        fields: Vec<(&'p str, Option<Value<'p>>)>,
    ) -> Self {
        Inst {
            kind,
            effect,
            role,
            args,
            active: true,
            fields,
            stamps: Vec::new(),
            loan: false,
            region: None,
            owns_region: false,
            thread: None,
            with: None,
            within: Vec::new(),
            stands_for: (Vec::new(), crate::syntax::Ground::NONE),
            canon: false,
        }
    }
}

impl Owns for Inst<'_> {
    /// Its type arguments, its fields and their write stamps, and the bindings of its clause
    /// environment no other holder shares.
    fn owned(&self) -> usize {
        let env = match &self.kind {
            InstKind::User { env, .. } => alone(env),
            InstKind::Root(_) | InstKind::Region(_) => 0,
        };
        heap(&self.args) + heap(&self.fields) + heap(&self.stamps) + env
    }
}

/// The bytes of the bindings at the head of `env` that nothing else holds, each with the list
/// of type arguments it binds: those its holder's drop frees.
fn alone(env: &Env<'_>) -> usize {
    let node = std::mem::size_of::<EnvNode<'_>>() + 2 * std::mem::size_of::<usize>();
    let nodes = std::iter::successors(env.as_ref(), |n| n.next.as_ref());
    (nodes.take_while(|n| Rc::strong_count(n) == 1))
        .map(|n| match &n.entry {
            Entry::Types(ts) => node + heap(ts),
            Entry::Name(..) | Entry::Active(_) | Entry::Refl(..) | Entry::Regions(_) => node,
        })
        .sum()
}

/// A continuation is resumed or cancelled once; until then it holds its captured frames.
#[derive(Clone)]
enum ContState<'p> {
    Fresh(Vec<K<'p>>),
    Resumed,
    Cancelled,
}

impl Cont<'_> {
    /// Whether it ran and suspended, as a task that has not started did not.
    fn has_run(&self) -> bool {
        !matches!(&self.state, ContState::Fresh(k) if matches!(k.last(), Some(K::TaskStart { .. })))
    }
}

#[derive(Clone)]
struct Cont<'p> {
    state: ContState<'p>,
    inst: Id,
    /// The capturing thread's clock: whoever resumes it acquires it (data-race monitor).
    clock: Clock,
    /// The task strand its frames run on: the one they were captured on, when a task of a
    /// `cross` handler ran there, taken up again by a resumer that knows all it did, else
    /// followed by a new strand of that task (`M::enter_cont`, `Hb::resume`).
    strand: Option<usize>,
    /// The table that handed it out, when that is its own `cross` handler's (`slot_next`,
    /// `slot_take_parked`): resumed, it runs as a task of that table, on its own strand.
    taken: Option<Id>,
    /// A `once` suspension: a cancel request on its device op may win (`device-cancel`).
    once: bool,
    /// The perform its frames were captured at, where a cancel starts unwinding them; `None`
    /// for a wrapper that runs no captured code (`task`, a completion).
    site: Option<&'p Expr>,
    /// The label it took entering a table (`slot_label`): the process its task belongs to
    /// (systems.md §21.12); a completion's wrapper takes its op's.
    label: i64,
    /// Parked by a group's join (`slot_group_join`): a `linear` clause's, which no cancel may
    /// reach, so a cancel of it halts (R-Device clause 15).
    joined: bool,
    /// A `strict` clause holding it called `migrate()`: its next `resume` runs it on another
    /// thread (R-Migrate clause 3).
    moves: bool,
    /// The thread it was captured on.
    thread: Thread,
    /// The thread its clause starts on, its `with`'s: a resume from there that moves nothing
    /// runs it where it was captured; a clause that moved since resumes it where it now runs.
    home: Thread,
}

impl Cont<'_> {
    fn fresh(&self) -> bool {
        matches!(self.state, ContState::Fresh(_))
    }
}

impl Owns for Cont<'_> {
    /// Its captured frames while it holds them, and its clock.
    fn owned(&self) -> usize {
        let frames = match &self.state {
            ContState::Fresh(k) => heap(k),
            _ => 0,
        };
        frames + heap(&self.clock)
    }
}

#[derive(Clone)]
enum Payload<'p> {
    Raise(&'p str, Vec<Value<'p>>),
    /// `abort(v)` from a `fallible` clause.
    Abort(Value<'p>),
    Cancel,
    /// A structured exit out of a body that `target`'s clause or `finally` resumed: it unwinds
    /// their frames as an abort through `resume` does, then continues as an exit past the `with`.
    Exit(Box<Exit<'p>>),
}

/// An abort travelling to the delimiter of instance `target`; `sites` follows the point of the
/// activation it is leaving: first the expression whose transfer started it, then past each
/// activation's bottom frame the point of the code under it (`M::crossing`).
#[derive(Clone)]
struct Unwind<'p> {
    target: Id,
    payload: Payload<'p>,
    sites: Sites<'p>,
}

impl Unwind<'_> {
    fn name(&self) -> &str {
        match &self.payload {
            Payload::Raise(op, _) => op,
            Payload::Abort(_) => "abort",
            Payload::Cancel => "cancel",
            Payload::Exit(x) => x.name(),
        }
    }
}

/// A structured exit (`return`, `break`, `continue`) transferring control up the frame stack.
/// A counted `for`'s counter: the next value, the bound, whether the bound is included, and the
/// integer type both have (`None` for `Int`). Once an inclusive loop has run at its bound it is
/// `done`, so the counter never steps past the bound.
#[derive(Clone, Copy, Debug)]
struct ForState {
    next: i128,
    hi: i128,
    inclusive: bool,
    done: bool,
    ty: Option<IntTy>,
}

impl ForState {
    fn new(lo: &Value<'_>, hi: &Value<'_>, inclusive: bool) -> R<ForState> {
        let (next, hi, ty) = match (lo, hi) {
            (Value::Int(a), Value::Int(b)) => (*a as i128, *b as i128, None),
            (Value::Fixed(t, a), Value::Fixed(_, b)) => (*a, *b, Some(*t)),
            (Value::Int(a), Value::Fixed(t, b)) => (t.wrap(*a as i128), *b, Some(*t)),
            (Value::Fixed(t, a), Value::Int(b)) => (*a, t.wrap(*b as i128), Some(*t)),
            _ => return ill("a `for` bound is not an integer"),
        };
        Ok(ForState {
            next,
            hi,
            inclusive,
            done: false,
            ty,
        })
    }

    /// The binder's value for the next iteration and the state after it, or `None` when the
    /// loop has ended.
    fn step<'p>(self) -> Option<(Value<'p>, ForState)> {
        let runs = !self.done && (self.next < self.hi || self.inclusive && self.next == self.hi);
        if !runs {
            return None;
        }
        let v = match self.ty {
            Some(t) => Value::Fixed(t, self.next),
            None => Value::Int(self.next as i64),
        };
        let after = match self.next == self.hi {
            true => ForState { done: true, ..self },
            false => ForState {
                next: self.next + 1,
                ..self
            },
        };
        Some((v, after))
    }
}

#[derive(Clone)]
enum Exit<'p> {
    Return(Value<'p>),
    Break(Option<&'p str>, Value<'p>),
    Continue(Option<&'p str>),
}

impl<'p> Exit<'p> {
    fn name(&self) -> &'static str {
        match self {
            Exit::Return(_) => "return",
            Exit::Break(..) => "break",
            Exit::Continue(_) => "continue",
        }
    }
    /// The value a `return` or `break` carries.
    fn value(self) -> Option<Value<'p>> {
        match self {
            Exit::Return(v) | Exit::Break(_, v) => Some(v),
            Exit::Continue(_) => None,
        }
    }

    /// Exit `x` at a loop labelled `label`: the value a `break` of it leaves the loop with, `None`
    /// for a `continue` of it, or `x` itself when it targets an outer one.
    fn at_loop(x: Box<Self>, label: Option<&str>) -> Result<Option<Value<'p>>, Box<Self>> {
        match &*x {
            Exit::Break(l, _) | Exit::Continue(l) if l.is_none() || *l == label => Ok(x.value()),
            _ => Err(x),
        }
    }
}

/// An exit that carries a value, while the value is evaluated (`K::ExitVal`).
#[derive(Clone, Copy)]
enum ValExit<'p> {
    Return,
    Break(Option<&'p str>),
}

/// Why a run stopped before its value: what `run_with` reports, and `eval_const` with the span
/// it stopped at.
pub(crate) enum Stop {
    Halt(String),
    /// The root `Panic`'s (or `Fatal`'s) op halted the run: its message, and the point of the
    /// user's own code it was performed from (`M::trap_site`, decision 4441). Boxed, as every
    /// rarer payload is, so a step's result stays a few words.
    Fatal(Box<(String, Span)>),
    Violation(Monitor, Obligation, String),
    Limit(Limit),
    IllFormed(String),
    /// A call of an extern under the compile-time root, which runs no foreign code
    /// (R-Comptime clause 1).
    Foreign(String),
    /// A run cut short by a sleep set: an equivalent schedule was already explored.
    Pruned,
}

type R<T> = Result<T, Stop>;

fn viol<T>(m: Monitor, msg: impl Into<String>) -> R<T> {
    viol_on(m, false, msg)
}

/// Monitor `m` fires, on storage only `unsafe` code reaches when `raw` (a raw slot, or a field
/// of a value held in one), or through a route the user's `unsafe` code made (`noalias`,
/// `alias::UNSAFE`): that, or any `raw` violation, is U1's obligation (systems.md §4.4);
/// every other is the checker's.
fn viol_on<T>(m: Monitor, raw: bool, msg: impl Into<String>) -> R<T> {
    let owes = if raw || m == Monitor::Raw {
        Obligation::Unsafe
    } else {
        Obligation::Checker
    };
    Err(Stop::Violation(m, owes, msg.into()))
}

/// The run found a construct that is not well-formed Core W (`RunResult::IllFormed`).
fn ill<T>(what: impl Into<String>) -> R<T> {
    Err(Stop::IllFormed(what.into()))
}

/// The operands a `K::Args` frame evaluates in order, borrowed from the program.
#[derive(Clone, Copy)]
enum Operands<'p> {
    Exprs(&'p [Expr]),
    Fields(&'p [FieldInit]),
}

impl<'p> Operands<'p> {
    fn get(self, i: usize) -> Option<&'p Expr> {
        match self {
            Operands::Exprs(es) => es.get(i),
            Operands::Fields(fs) => fs.get(i).map(|f| &f.value),
        }
    }
    fn len(self) -> usize {
        match self {
            Operands::Exprs(es) => es.len(),
            Operands::Fields(fs) => fs.len(),
        }
    }
}

#[derive(Clone)]
enum Then<'p> {
    /// A function, and the frame argument the check marked at its call (`Index::frame_arg`).
    Fn(&'p FnDecl, Vec<Ty>, Ids, Option<usize>),
    /// A closure, whether its call is by name in the activation its literal made it in, where
    /// the check runs its body (its activation's points are that activation's), its call's
    /// frame argument, and the box a `dyn` call found before its arguments, which must be there
    /// when its body starts (R-Dyn clause 10).
    Closure(Shared<Closure<'p>>, Ids, bool, Option<usize>, Option<Id>),
    Extern(&'p ExternDecl),
    /// The op and the perform expression, which a blocked `Lock.with_lock` evaluates again.
    Perform(Id, &'p str, &'p Expr),
    /// A struct literal or a variant call, built in place.
    Lit(NewLit<'p>),
    /// An array literal: its operands are its elements, in index order (R-Array).
    Array,
    New(NewLit<'p>, Id),
    With {
        decl: &'p HandlerDecl,
        targs: Vec<Ty>,
        cap: &'p str,
        caps: Ids,
        body: &'p Block,
    },
    /// A built-in call: its capability arity, its type arguments, every argument (`builtin_done`
    /// reads those it did not evaluate as places or names) and its capabilities; a panic site's
    /// panic is reported at the call (R-Comptime clause 5).
    Builtin {
        name: Builtin,
        arity: CapArity,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        caps: Ids,
    },
    /// `slot_submit`'s device op: the call's arguments, the op, the `[w, k]` already held, and
    /// whether its capability is the root's `Loopback`.
    Submit(&'p [Expr], DeviceOp, Vec<Value<'p>>, bool),
    /// `sys_run`'s, `sys_try`'s or `sys_run_in`'s device op and its call: the operands are
    /// evaluated, then the op runs to completion (or blocks the call until it is enabled), is
    /// tried once, or runs as an entry of a table.
    Sys(DeviceOp, &'p Expr, SysCall<'p>),
}

/// What a `K::Args` frame holds: the operands `ops` of `at`, evaluated in `env`, the values of
/// those `done`, and the transfer `then` runs on them. Boxed, the largest frame a call makes,
/// so every frame stays a few words.
#[derive(Clone)]
struct ArgFrame<'p> {
    at: &'p Expr,
    ops: Operands<'p>,
    done: Vals<'p>,
    env: Env<'p>,
    then: Then<'p>,
}

/// What a literal builds from its operands: in place, or once a `new`'s allocation returns.
#[derive(Clone)]
enum NewLit<'p> {
    /// The literal's `i`th field is declared field `.2[i]` (`literal_slots`).
    Struct(&'p StructDecl, Vec<Ty>, Rc<[usize]>),
    /// The enum's type arguments only size a boxed variant's storage.
    Variant(&'p EnumDecl, &'p VariantDecl, Vec<Ty>),
    /// A `dyn[c]` box of this closure, of layout `.1` (`Index::dyn_layout`); the operands are
    /// the boxes it captured (R-Dyn).
    Dyn(Shared<Closure<'p>>, (usize, usize)),
    /// `new[c] (e)`: the one operand's value, boxed as it is (`box_value`).
    Value,
}

/// How an allocation is placed on the storage its `alloc` returns.
#[derive(Clone, Copy)]
struct Placing {
    layout: (usize, usize),
    /// A region owner's bump: its bytes are the owner's to keep apart, not leased.
    owner: bool,
}

/// What a `K::DestroyList` does once its items are destroyed, before it delivers its value.
#[derive(Clone, Copy)]
enum ListEnd {
    Nothing,
    /// The items are a tracked or pool region's: its release finishes.
    Release(Id),
    /// The items are the fields of box `.0`: `free⟨r⟩` reclaims its storage.
    Reclaim(Id),
}

/// Frames of the explicit continuation.
#[derive(Clone)]
enum K<'p> {
    Stmts {
        b: &'p Block,
        next: usize,
        env: Env<'p>,
        cells: Vec<Id>,
        bind: Option<&'p str>,
        /// The block activation, which a region made in it records (`made_in`).
        scope: Id,
    },
    /// A block activation evaluating its tail, or a `match` arm's body; `end` is where it ends.
    Tail {
        cells: Vec<Id>,
        scope: Id,
        end: Site<'p>,
    },
    /// The operands of a call or literal, whose transfer runs once they are evaluated.
    Args(Box<ArgFrame<'p>>),
    BinR {
        op: BinOp,
        rhs: &'p Expr,
        env: Env<'p>,
    },
    BinL {
        op: BinOp,
        lhs: Value<'p>,
    },
    If {
        t: &'p Block,
        e: &'p Block,
        env: Env<'p>,
    },
    Event,
    /// `shield { … }`: a continuation capturing it cannot be cancelled.
    Shield,
    /// `within B { … }`: a bounded extent, as a call of a function declared `with B`
    /// (`effect-row`, `row.rs`).
    Within(Bounded<'p>),
    Loop {
        label: Option<&'p str>,
        body: &'p Block,
        env: Env<'p>,
    },
    /// A counted `for` (`e`) evaluating its bounds: `lo` once its value is known.
    ForBounds {
        e: &'p Expr,
        env: Env<'p>,
        lo: Option<Value<'p>>,
    },
    /// A `par` (`e`) evaluating its width, before any branch starts.
    ParWidth {
        e: &'p Expr,
        env: Env<'p>,
    },
    /// A counted `for` (`e`) running the iteration whose binder is `cell`; `state` is the
    /// counter for the next one.
    For {
        e: &'p Expr,
        state: ForState,
        cell: Id,
        env: Env<'p>,
    },
    /// `comptime for`: iteration `next` over `items` runs next, binder `var` added to `env`.
    FieldLoop {
        var: &'p str,
        items: Vec<ReflBind>,
        next: usize,
        body: &'p Block,
        env: Env<'p>,
    },
    /// A reflected literal (W-FieldLoop clause 5): field `vals.len()` of `items` is evaluated
    /// next, binder `field` added to `env`; `vals` are the fields evaluated so far, which an
    /// abort or exit out of `value` destroys last first, and `lit` builds the value from them.
    ReflectLit {
        field: &'p str,
        items: Vec<ReflBind>,
        vals: Vec<Value<'p>>,
        value: &'p Block,
        env: Env<'p>,
        lit: Box<NewLit<'p>>,
    },
    /// The assignment `at` to `place`, evaluating its value.
    Assign {
        place: &'p Expr,
        env: Env<'p>,
        at: &'p Expr,
    },
    /// `abort(v)` (`at`) evaluating `v`.
    Abort {
        inst: Id,
        at: &'p Expr,
    },
    /// `resume k(v)` (`at`) evaluating `v`.
    Resume {
        k: &'p str,
        env: Env<'p>,
        at: &'p Expr,
    },
    /// A drive in its clause's tail position (`at`, `Index::tail_drive`) of continuation
    /// `cont`, resuming it with `v` or cancelling it (`None`): directly above the clause's
    /// frame, it runs once the clause's blocks have ended (`M::drive_cont`).
    TailDrive {
        cont: Id,
        v: Option<Value<'p>>,
        at: &'p Expr,
    },
    /// A function, closure or extern activation of `body`, entered from point `site` of its
    /// caller.
    Call {
        name: &'p str,
        cells: Vec<Id>,
        foreign: Option<Abi>,
        site: Option<&'p Expr>,
        body: &'p Block,
        /// A closure called by name in the activation its literal made it in: its points are
        /// that activation's (`M::runs_inline`).
        inline: bool,
        /// A closure's activation: the block activation whose code its body is
        /// (`Closure::made_in`).
        made_in: Option<Id>,
        /// A std activation the program called, a synchronising operation inside which was a
        /// pause point: its return is that point instead (`pause.rs`).
        pause: bool,
        /// Runs as an extern's foreign code, which its declared row vouches for (`row.rs`): an
        /// extern's activation, or a closure that code made.
        vouched: bool,
        /// The bound a function declared `with` one is held to (`effect-row`), and its frame's
        /// chunk, when the call R-FrameAlloc clause 5 names entered it.
        rare: Option<Box<ActRare<'p>>>,
    },
    /// A clause activation, entered from point `site` of the performer (or of the `with` a
    /// `raise` clause runs at). A `captured` clause's perform suspended into that continuation:
    /// under it is its `with`'s code, not the performer's (`Crossing::Resumed`).
    Clause {
        inst: Id,
        op: &'p str,
        cells: Vec<Id>,
        excl: bool,
        site: Option<&'p Expr>,
        captured: Option<Id>,
        /// The bound a canonical capability's or a `terminal` clause is held to (`effect-row`),
        /// and its frame's chunk, when a clause's non-tail drive runs it (R-FrameAlloc clauses 6
        /// and 8, `M::nested_clause_cap`).
        rare: Option<Box<ActRare<'p>>>,
    },
    Terminal {
        op: &'p str,
    },
    /// The delimiter: continuations capture up to and including it. A `held` task's own
    /// (`task(f)`, `task` set) delimits the task's frames, which are not the `with` body's.
    WithBody {
        inst: Id,
        task: bool,
        /// A task's frame chunk (R-FrameAlloc clause 1), given back where the task ends.
        frame: Option<FrameChunk>,
        /// A `task_in(g, f)` task's group of its table, which its end leaves (R-Device clause 15).
        group: Option<u32>,
    },
    /// Completion of a `with`: `finally`, then deactivation.
    WithOuter {
        inst: Id,
        /// The thread the `with` was entered on, which its exit runs on again.
        thread: Thread,
    },
    Finally {
        inst: Id,
        v: Value<'p>,
    },
    /// Below a resumed continuation: `resume` returns here, where the resumer runs (`back`);
    /// `site` is the resumer's point (its `resume`, `cancel` or scheduling built-in). `end`: the
    /// base frame of a task of a `cross` handler above completed, and the table the task's end
    /// releases into (`M::base_ended`, `M::leave_cont`). `thread`: the resumer's, which it runs
    /// on again whatever thread the continuation ran on (`Cont::moves`).
    ResumeRet {
        inst: Id,
        loan: bool,
        cancel: bool,
        back: Run,
        end: Option<Id>,
        site: Option<&'p Expr>,
        thread: Thread,
    },
    /// The guard of guarded expression `x`.
    Guard {
        guard: &'p Guard,
        env: Env<'p>,
        x: &'p Expr,
    },
    Cleanup {
        pending: Box<Unwind<'p>>,
    },
    /// The drop glue of `obj`, run from point `site` (the `destroy` whose chain reaches it).
    DropBody {
        obj: Id,
        caps: DropCaps<'p>,
        site: Option<&'p Expr>,
    },
    DestroyList(Box<DestroyList<'p>>),
    /// A `new` allocating: the value is built once `alloc` through `region` returns, or
    /// destroyed with the capabilities `env` resolves if it aborts (R-Edge clause 11).
    Alloced {
        lit: Box<NewLit<'p>>,
        vals: Vec<Value<'p>>,
        region: Id,
        env: Env<'p>,
        /// What the value is placed on: the storage `alloc` returns, of this layout, leased
        /// unless a region owner's own bump made it (`storage.rs`).
        at: Placing,
    },
    /// An `Rc` or `Arc` allocation: the cell takes `payload` once `alloc` through `region`
    /// returns; an aborted one destroys it with the capabilities `env` resolves (R-Edge clause
    /// 11).
    RcAlloced {
        count: Count,
        region: Id,
        payload: Box<Value<'p>>,
        env: Env<'p>,
        at: Placing,
    },
    /// A raw allocation: `alloc` through `region` returns, then `len` slots of `elem` bytes,
    /// each `align`-aligned, are allocated on its storage (placed `at`, which may align the
    /// block to more, W-Align clause 5).
    RawAlloced {
        region: Id,
        len: usize,
        elem: usize,
        align: usize,
        at: Placing,
    },
    /// `resize_raw` of raw allocation `alloc` to `len` slots: an owner's answer, or a handler's
    /// clause's `&mut Mem` in `cell`, read back (decision 668).
    Resized {
        alloc: Id,
        len: usize,
        cell: Option<Id>,
    },
    /// `realloc_raw` of raw allocation `alloc` to `len` slots through instance `inst`, the new
    /// storage placed `at` (decision 1241): after its `resize` clause, the block it borrowed in
    /// `cell`, read back; after its `alloc`, the block returned (`cell` none); after its `free`
    /// of the old block, the allocation the slots moved to (`moved`).
    Realloced {
        alloc: Id,
        len: usize,
        inst: Id,
        at: Placing,
        cell: Option<Id>,
        moved: Option<Id>,
        env: Env<'p>,
    },
    /// The bottom of an allocator clause the interpreter runs for its own storage (`nest.rs`):
    /// what the built-in or frame end that asked does with its value.
    Nested(Box<Nest<'p>>),
    /// The operand a trapping built-in owns while its `Panic` op runs, which never returns: an
    /// abort that unwinds it destroys it with the capabilities `env` resolves (R-Edge clause 11).
    Trapped {
        val: Value<'p>,
        env: Env<'p>,
    },
    /// `e.f` (`at`) on a value that is not a place: the rest of the temporary is dropped.
    Project {
        field: &'p str,
        at: &'p Expr,
    },
    /// The bottom of a `par` branch: its end counts down the group.
    ParBranch {
        group: Id,
        cells: Vec<Id>,
    },
    /// Below the first branch of a `par`, on the parent's stack: the join.
    ParJoin {
        group: Id,
    },
    /// The top frame of a not-yet-started task (`task(f)`): resuming it calls `f`.
    TaskStart {
        f: Shared<Closure<'p>>,
    },
    /// The guard of a moved capture of a task cancelled before it started, with the task's
    /// environment (R-Held clause 9); pushed only while that cancel unwinds.
    StartGuard {
        guard: &'p Guard,
        env: Env<'p>,
    },
    /// The cells of the moved captures of a task cancelled before it started, ended after its
    /// start guards ran, at its literal, where the check judges its start.
    StartEnd {
        at: &'p Expr,
        cells: Vec<Id>,
    },
    /// The executor cancelled the task: once its unwinding is done, the process halts.
    CancelHalt,
    /// The `match` `at` choosing an arm.
    Match {
        arms: &'p [MatchArm],
        env: Env<'p>,
        at: &'p Expr,
    },
    /// The value of `return v` or `break 'l v` (`.1`) is being evaluated.
    ExitVal(ValExit<'p>, &'p Expr),
    /// An exit paused while a `finally` runs; `at` is its exit expression,
    /// the running point again when it resumes.
    ExitResume {
        pending: Box<Exit<'p>>,
        at: Option<&'p Expr>,
    },
    /// The critical section of mutex `mutex`, taken by the `with_lock` at `site`.
    LockRelease {
        mutex: Id,
        site: Option<&'p Expr>,
    },
    /// The top frame of a paused task's continuation (`pause.rs`): resumed, the task goes on
    /// with `v`, the result of the operation it paused after.
    Pause {
        v: Value<'p>,
    },
    /// The wrapper of a completed device op: resumes `k` with the completion, or cancels `k`
    /// when there is none.
    Complete {
        k: Id,
        v: Option<Value<'p>>,
        /// The op is a `once` `op_timeout`, whose completion a cancel request made before
        /// `slot_take` takes back (R-Device clause 7).
        sleep: bool,
    },
}

impl<'p> K<'p> {
    /// The bounded extent this frame is, if any.
    fn bound(&self) -> Option<&Bounded<'p>> {
        match self {
            K::Call { rare, .. } | K::Clause { rare, .. } => rare.as_ref()?.bound.as_ref(),
            K::Within(b) => Some(b),
            _ => None,
        }
    }

    /// What a `Stack` counts of this frame, by one `match`: whether it is an extern call, whether
    /// it is a `finally`, and whether the monitor reads it: a bounded extent, or code above which
    /// another extent's own is not (a resumed continuation).
    #[inline]
    fn marks(&self) -> Marks {
        match self {
            K::Call { foreign, rare, .. } => Marks {
                foreign: foreign.is_some(),
                ..Marks::of_rare(rare)
            },
            K::Clause { rare, .. } => Marks::of_rare(rare),
            K::Within(_) => Marks {
                watched: true,
                bounded: true,
                ..Marks::NONE
            },
            K::ResumeRet { .. } => Marks {
                watched: true,
                ..Marks::NONE
            },
            K::Finally { .. } => Marks {
                finally: true,
                ..Marks::NONE
            },
            _ => Marks::NONE,
        }
    }
}

/// What a `Stack` counts of a frame (`K::marks`).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Marks {
    foreign: bool,
    finally: bool,
    watched: bool,
    bounded: bool,
}

impl Marks {
    const NONE: Marks = Marks {
        foreign: false,
        finally: false,
        watched: false,
        bounded: false,
    };

    /// An activation's: watched and bounded when it is held to a bound.
    fn of_rare(rare: &Option<Box<ActRare<'_>>>) -> Marks {
        let bound = rare.as_ref().is_some_and(|r| r.bound.is_some());
        Marks {
            watched: bound,
            bounded: bound,
            ..Marks::NONE
        }
    }
}

/// What an activation (`K::Call`, `K::Clause`) seldom holds, behind one box so that every
/// frame stays small: the bound it is held to (`effect-row`), its frame's chunk, given back
/// where the activation ends (R-FrameAlloc), and the result type its value is checked at where
/// it returns (`region-identity`).
#[derive(Clone, Default)]
struct ActRare<'p> {
    bound: Option<Bounded<'p>>,
    frame: Option<FrameChunk>,
    identity: Option<Ty>,
}

impl<'p> ActRare<'p> {
    /// Both, boxed; `None` when there is neither.
    fn boxed(bound: Option<Bounded<'p>>, frame: Option<FrameChunk>) -> Option<Box<Self>> {
        (bound.is_some() || frame.is_some()).then(|| {
            Box::new(ActRare {
                bound,
                frame,
                identity: None,
            })
        })
    }
}

/// A `K::DestroyList`'s: `items` destroyed in order with `caps`, then its `end`, then `then`
/// delivered.
#[derive(Clone)]
struct DestroyList<'p> {
    items: VecDeque<Value<'p>>,
    caps: DropCaps<'p>,
    then: Value<'p>,
    end: ListEnd,
}

impl<'p> DestroyList<'p> {
    fn frame(
        items: VecDeque<Value<'p>>,
        caps: DropCaps<'p>,
        then: Value<'p>,
        end: ListEnd,
    ) -> K<'p> {
        K::DestroyList(Box::new(DestroyList {
            items,
            caps,
            then,
            end,
        }))
    }
}

/// A frame stack that counts its extern calls (`K::marks`), so whether the running code is
/// foreign (`M::in_foreign`) is known without walking the stack, and indexes the frames the
/// `effect-row` monitor reads (`row.rs`), so a perform finds them without walking it either.
/// It counts its `finally` frames too, so a borrow of handler state walks it only while one
/// runs (`M::in_finally`).
#[derive(Clone, Default)]
struct Stack<'p> {
    frames: Vec<K<'p>>,
    foreign: usize,
    /// The indices of the watched frames, ascending.
    watched: Vec<usize>,
    /// The bounded activations among them.
    bounded: usize,
    /// The `K::Finally` frames.
    finally: usize,
}

impl<'p> Stack<'p> {
    /// The bytes its frames take in a copy (`M::bytes`).
    fn bytes(&self) -> usize {
        std::mem::size_of_val(&self.frames[..]) + std::mem::size_of_val(&self.watched[..])
    }

    fn push(&mut self, f: K<'p>) {
        let m = f.marks();
        if m != Marks::NONE {
            self.foreign += usize::from(m.foreign);
            self.finally += usize::from(m.finally);
            if m.watched {
                self.watched.push(self.frames.len());
                self.bounded += usize::from(m.bounded);
            }
        }
        self.frames.push(f);
    }

    fn pop(&mut self) -> Option<K<'p>> {
        let f = self.frames.pop()?;
        let m = f.marks();
        if m != Marks::NONE {
            self.foreign -= usize::from(m.foreign);
            self.finally -= usize::from(m.finally);
            if m.watched {
                self.watched.pop();
                self.bounded -= usize::from(m.bounded);
            }
        }
        Some(f)
    }

    /// The frames from `at` up, taken off for a continuation.
    fn split_off(&mut self, at: usize) -> Vec<K<'p>> {
        let frames = self.frames.split_off(at);
        for m in frames.iter().map(K::marks).filter(|&m| m != Marks::NONE) {
            self.foreign -= usize::from(m.foreign);
            self.finally -= usize::from(m.finally);
            self.bounded -= usize::from(m.bounded);
        }
        self.watched
            .truncate(self.watched.partition_point(|&i| i < at));
        frames
    }

    /// A continuation's frames, pushed back.
    fn extend(&mut self, frames: Vec<K<'p>>) {
        self.frames.reserve(frames.len());
        for f in frames {
            self.push(f);
        }
    }

    fn clear(&mut self) {
        self.frames.clear();
        self.foreign = 0;
        self.finally = 0;
        self.watched.clear();
        self.bounded = 0;
    }

    /// The top frame, for its fields: a caller never changes its variant.
    fn last_mut(&mut self) -> Option<&mut K<'p>> {
        self.frames.last_mut()
    }

    /// Puts `f` where the top frame was, as a pop and a push would: a frame going on to its
    /// next stage in place. Neither is a frame the stack counts (`K::marks`).
    fn replace_top(&mut self, f: K<'p>) {
        let top = self.frames.last_mut().expect("a frame to replace");
        debug_assert!(top.marks() == Marks::NONE && f.marks() == Marks::NONE);
        *top = f;
    }

    /// Frame `i`, for its fields: a caller never changes its variant.
    fn get_mut(&mut self, i: usize) -> Option<&mut K<'p>> {
        self.frames.get_mut(i)
    }

    /// The `finally` frames on the stack (`K::Finally`).
    fn finally(&self) -> usize {
        self.finally
    }

    /// The extern calls on the stack.
    fn foreign(&self) -> usize {
        self.foreign
    }

    /// The bounded activations on the stack (`K::bound`).
    fn bounded(&self) -> usize {
        self.bounded
    }

    /// The indices of the watched frames on the stack, ascending (`K::watched`).
    fn watched(&self) -> &[usize] {
        &self.watched
    }
}

impl<'p> std::ops::Deref for Stack<'p> {
    type Target = [K<'p>];

    fn deref(&self) -> &[K<'p>] {
        &self.frames
    }
}

#[derive(Clone)]
enum Mode<'p> {
    Eval(&'p Expr, Env<'p>),
    Ret(Value<'p>),
    Unwind(Box<Unwind<'p>>),
    Exit(Box<Exit<'p>>),
    /// A device call that blocked, its operands evaluated: it is tried again as it stands.
    Again(Box<Blocked<'p>>),
}

// Every turn moves a step's result and pushes or pops a frame: past 96 bytes a frame's moves
// cost more than its rare fields would behind a box. A variant that would grow them boxes them.
const _: () = {
    use std::mem::size_of;
    assert!(size_of::<R<Mode<'static>>>() <= 48);
    assert!(size_of::<K<'static>>() <= 96);
    assert!(size_of::<Value<'static>>() <= 48);
};

/// How the machine takes the step that evaluates a leaf operand (`eval::Leaf`, a literal or a
/// variable): in the turn of the frame that asked for it, when its own turn could do nothing
/// else (`Fused`, a run with no observer), or in a turn of its own (`Plain`, as a run with a step
/// sink, a walk or sleep sets takes every step). Both leave the same run: result, trace, stdout,
/// answers and fuel (tests/steps.rs).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Steps {
    #[default]
    Fused,
    Plain,
}

/// Run state a copy of the machine (an explore checkpoint, `run.rs`) does not carry: an
/// observer of the run (its step sink, walk or sleep sets), or the classes of its choices. A
/// copy starts without it (`T::default()`); `explore` copies only runs that have no observer.
#[derive(Default)]
struct Outside<T>(T);

impl<T: Default> Clone for Outside<T> {
    fn clone(&self) -> Self {
        Outside(T::default())
    }
}

impl<T> std::ops::Deref for Outside<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Outside<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

/// The whole state of a run: an explore checkpoint is a `clone` of it (`run.rs`), so a field
/// added here is in every checkpoint unless its type is `Outside`, and is counted in `M::bytes`
/// when it grows.
#[derive(Clone)]
struct M<'a, 'p, 't> {
    idx: &'a Index<'p>,
    k: Stack<'p>,
    /// Locals and objects, whose slots a run reuses once they end (`Arena`).
    cells: Arena<Cell<'p>>,
    objs: Arena<Obj<'p>>,
    insts: Tracked<Inst<'p>>,
    /// By instance: the write stamp its latest clause entry took (0 before its first), after
    /// which a borrow of or through its state was taken or not (receiver-loan, frozen-referent:
    /// `place.rs` `check_access`, `through`); apart from `insts`, so two entries commute with
    /// each other and with reads of the instance.
    entered: Tracked<u64>,
    regions: Tracked<Region>,
    conts: Tracked<Cont<'p>>,
    queues: Tracked<VecDeque<Value<'p>>>,
    trace: Vec<String>,
    /// The bytes the root `Stdout` wrote, in order.
    stdout: Vec<u8>,
    /// What the path may still spend of its `Limits`: fuel and each `Rare` choice. `depth`
    /// bounds the stack and is never spent.
    left: Limits,
    thread: Thread,
    threads: Thread,
    /// Answers for the first choice points; later ones answer `false`.
    forced: Answers<'a>,
    /// Every choice made so far, in order: `coin()` and the scheduler's ghost choices.
    made: Vec<bool>,
    /// The indices into `made` of the pause points' answers (`Choice::Pause`), an index space of
    /// their own (`CoinPath::pauses`, systems.md §21.17).
    paused: Vec<usize>,
    /// The indices into `made` of the weak-memory choices' answers (`Choice::space`), an index
    /// space of their own (`CoinPath::weak`, core.md §4 *Weak memory*).
    weakly: Vec<usize>,
    /// The indices into `made` of the answers that continue a `choice(n)` chain past its first
    /// answer (`choose_below`): a `true` there moves the same choice one option further, no
    /// further deviation, so `explore` orders paths by the answers that are not (decision 4310).
    chained: Vec<usize>,
    /// The executors installed and not yet ended whose tasks pause (`pause::EXECUTORS`): with
    /// none, an atomic operation looks no further for a pause point.
    executors: usize,
    /// The continuation of a pause whose executor's `preempt` clause is running: the clause's
    /// draw answers `true` without a choice of its own, the pause's being that draw (`pause.rs`).
    pausing: Option<Id>,
    /// How many performs, built-in calls and choices the run has made: what another task could
    /// observe of the running one is made by one of them (`pause.rs`).
    effects: u64,
    /// The last pause point answered `false`, its index into `made`, and `effects` then.
    unpaused: Option<(usize, u64)>,
    /// The indices into `made` of the pause points answered `false` after which their task ended
    /// with no effect: pausing there runs the others before nothing they could observe, so
    /// `explore` takes no child there (systems.md §21.17).
    fixed: Vec<usize>,
    /// Under `explore`'s sampling, the class of each choice the run offers, by its index into
    /// `made` (`choice_class`); `None` when the run does not record them. A copy records none: a
    /// run resumed from one records those after it (`M::resumed`).
    classes: Outside<Option<Vec<u64>>>,
    /// What a run that explains its path records (`explain_path`): each `true` answer and each
    /// completion or wake-up the program named.
    notes: Option<Vec<explain::Note<'p>>>,
    /// The expression evaluated last (violation location).
    span: Span,
    /// Block activations so far; the next one's id.
    scopes: Id,
    /// By `held` literal (`Held::lit`), what owns its moved cells.
    helds: Tracked<Moves>,
    /// The step sink of a traced run.
    #[allow(clippy::type_complexity)]
    sink: Outside<Option<&'a mut dyn FnMut(&Step<'_>)>>,
    /// Steps reported so far.
    steps: u64,
    /// The call being evaluated: a blocked built-in call or `Lock.with_lock` is evaluated again
    /// from it. A perform sets it after its arguments, which would otherwise have left it there.
    cur_expr: Option<&'p Expr>,
    /// The expression whose transfer of control is in progress in the running activation: a
    /// call, perform, allocation, built-in, `resume`, `cancel` or `with`. An activation it
    /// enters keeps it as its frame's site (`K::Call`, `K::Clause`, `K::ResumeRet`).
    point: Option<&'p Expr>,
    /// While `dropped` releases an owner: the point of the code that drops it, which its
    /// backing's clauses run for (`backing_ran`).
    releasing: Option<Option<Site<'p>>>,
    /// The run-order edges a walked run took (`explore` given a walk).
    walk: Outside<Option<&'a mut Walk>>,
    /// `Atomic[T]` cells: their latest stores (`weak::AtomicCell`).
    atomics: Tracked<AtomicCell>,
    /// `Mutex[T]` cells: inner storage cell, lock state, and synchronisation clock.
    mutexes: Tracked<MutexCell>,
    tables: Tracked<SlotTable<'p>>,
    /// Simulated threads; `sims[cur_sim]` is the running one, whose stack is `k`.
    sims: Tracked<Sim<'p>>,
    cur_sim: usize,
    /// The sleeping thread `load` resumed at its deadline, and that deadline: its device call,
    /// tried again, completes (`waits`).
    woke: Option<(usize, i64)>,
    groups: Tracked<ParGroup>,
    /// The simulated device's descriptors; a `Value::Fd` indexes them.
    fds: Tracked<Desc>,
    /// The simulated device's file tree (R-Path): node 0 is the root directory `op_cwd` opens,
    /// and under the host's overlay node 1 the working directory (`FsNode::tree`).
    files: Tracked<FsNode>,
    /// The tree's name changes no sync of a directory has made durable, oldest first
    /// (systems.md §21.14): what a crash may take back. Changed only with `files`, so the
    /// accesses `files` records cover it.
    names_unsynced: Vec<files::NameChange>,
    /// The host's directories the run was given, held from its start (`HostDirs`).
    host_dirs: files::HostDirs,
    /// The label (R-Device clause 14) of the process whose device op runs now: its continuation's
    /// for an op a slot table completes, else 0. Each unsynced change records it (`by`).
    op_by: i64,
    /// The simulated device's clock (`op_now`), one element: the latest deadline of the timers
    /// completed so far on this path, so a path's clock is its own timer history; sleepers'
    /// deadlines count from it too (`SimState::sleeps`).
    device_clock: Tracked<i64>,
    /// How many simulated threads sleep out a deadline (`SimState::sleeps`), one element: a reap
    /// reads it before it orders its timers against their deadlines (`M::next_wake`).
    sleepers: Tracked<usize>,
    /// Which order this path's device completes enabled entries in, one element: `None` until
    /// the first reap where the oldest is not the earliest deadline, then whether it is the
    /// oldest first (`M::oldest_first`, decision 11798).
    device_order: Tracked<Option<bool>>,
    /// The simulated device's entropy stream (`op_getrandom`), one element: the bytes drawn so
    /// far on this path, so a path's draws are the stream from its start (`device::sim_entropy`).
    device_entropy: Tracked<u64>,
    /// The inode number the simulated tree's next node takes (systems.md §27.3), one element:
    /// each node made reads and advances it, so two creations do not commute where a record
    /// shows their order.
    inodes: Tracked<u64>,
    /// Raw allocations (`alloc_raw`): a `Value::Ptr` indexes them.
    raw: Tracked<RawAlloc<'p>>,
    /// The footprint of the running transition (decision 403): what every `Tracked` container
    /// and the data-race monitor record their accesses in, for the sleep sets.
    log: Rc<Log>,
    hb: Hb,
    /// The sleep sets of this run, when reducing.
    sleep: Outside<Option<Sleep<'t>>>,
    prep: &'t Prepared<'p>,
    /// A `let x: T = uninit` ran: until one has, no value holds `Value::Uninit` (R-Init).
    uninit_made: bool,
    /// A region owner was made: until one has, no value holds one (`M::held_owners`).
    owners_made: bool,
    /// The frees the running step owes through an allocator's clause (`M::give`): `None`
    /// between steps, as the step ends by running them (`M::drain`).
    owing: Option<Owing<'p>>,
    /// The storage block `bytes_storage` made of each byte array's range, so every call names
    /// it.
    byte_blocks: std::collections::HashMap<(Id, usize, usize), Id>,
    /// The modelled address of each byte array a block was last made over
    /// (`storage::bytes_base`), so a block made after its array moved is a new one.
    bytes_homes: std::collections::HashMap<Id, usize>,
    /// The raw allocation that is each array's view (`array::array_view_alloc`), so every
    /// view of one array names the same slots. Outside the sleep sets' footprint: which of two
    /// commuting views makes it changes only its id, which is opaque as an allocation's is.
    array_views: std::collections::HashMap<Id, Id>,
    /// Where each array a view was made of (`array_op`), or `bytes_storage` was given whole,
    /// was held in place then, with the objects holding it there (`place::Home`): the place a
    /// store through the view writes, for frozen-referent's
    /// stamps (`place::home`, which checks it still holds the object, else finds the outermost
    /// holder that does). Outside the sleep sets' footprint: only those stamps read it.
    homes: std::collections::HashMap<Id, Home<'p>>,
    /// The view allocation for each static byte sequence a `b"…"` literal or `str_bytes`
    /// viewed (`bytes::static_bytes`): made at first use and never freed, as native code's
    /// read-only global, so commuted first uses differ only in an opaque id.
    statics: std::collections::HashMap<Vec<u8>, Id>,
    /// The cell of each static a borrow named (`array::static_place`), under the same rule.
    static_cells: std::collections::HashMap<object::Static<'p>, Id>,
    /// The storage of each `static` item, by name and, where each thread has its own, thread
    /// (`statics.rs`), and the region that holds them, which no owner releases.
    static_raws: std::collections::HashMap<(&'p str, Option<Thread>), Id>,
    static_region: Option<Id>,
    /// By the address `ptr_cast` left of it, each pointer cast to another type, and its own.
    casts: std::collections::HashMap<usize, (Id, usize, Ty)>,
    /// A run under the compile-time root (`eval_const`), where an `extern` call stops the run
    /// (R-Comptime clause 5).
    comptime: bool,
    /// When set, the run stops at its next refill, `Limit::Fuel` (`Setup::cancel`).
    cancel: Option<&'a std::sync::atomic::AtomicBool>,
    /// The fuel a cancellable run holds beyond `left.fuel`, its hand, which `pay` refills from
    /// `POLL_FUEL` at a time; 0 for every other run, whose hand is all its fuel.
    reserve: u64,
    /// How leaf operands are evaluated (`Steps`): `Plain` under an observer, else as the
    /// program's runs are prepared to (`Prepared::steps`).
    stepping: Steps,
    /// What the run holds live, against `MAX_MEMORY`. Like fuel it is not a footprint: a
    /// reduction may explore one order of commuting transitions and not another whose peak
    /// exceeds the limit.
    mem: usize,
    /// The bounded activations entered so far: the next one's id (`row.rs`).
    acts: u32,
    /// Writes so far (frozen-referent): each write is stamped with its count, and a borrow
    /// records it when taken (`Access::epoch`), so a write stamped after it came later. Only
    /// compared with the stamps of the storage a borrow reaches, so not a footprint: a write
    /// to that storage touches it.
    stamp: u64,
    /// The run's first frozen-referent hit, reported where the run ends (`frozen_report`).
    frozen: std::cell::RefCell<Option<FrozenHit>>,
    /// The `noalias` monitor (`alias.rs`, core.md §8.24): the live activations with a parameter
    /// native code marks `noalias`, and the run's first hit.
    na: alias::Na<'p>,
    /// The provenance tag of the access being made (`Place::via`, core.md §8.24): a walk sets
    /// it to the tag of the place it ended in (`walk_in`), and an access tells `na` it.
    via: std::cell::Cell<u64>,
}

/// The elements a checkpoint copies per unit of fuel it must save (`M::elements`): eight,
/// measured against one to thirty-two over echo, Raft and every tests/std program
/// (docs/research/explore-checkpoints.md §11).
const COPY_WEIGHT: usize = 8;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The containers a checkpoint shares chunk by chunk rather than copies (`por::Chunks`):
    /// every `Tracked` and `Arena` of the machine, and the data-race monitor's.
    fn chunked(&mut self) -> [&mut dyn Chunked; 22] {
        [
            &mut self.cells,
            &mut self.objs,
            &mut self.insts,
            &mut self.entered,
            &mut self.regions,
            &mut self.conts,
            &mut self.queues,
            &mut self.helds,
            &mut self.atomics,
            &mut self.mutexes,
            &mut self.tables,
            &mut self.sims,
            &mut self.groups,
            &mut self.fds,
            &mut self.files,
            &mut self.device_clock,
            &mut self.sleepers,
            &mut self.device_order,
            &mut self.device_entropy,
            &mut self.inodes,
            &mut self.raw,
            &mut self.hb,
        ]
    }

    /// Shares its chunked containers with a copy made next (`Checkpoint::of`): the copy costs
    /// a count per chunk, and each later write, by either, to a chunk they share copies it.
    fn share(&mut self) {
        for c in self.chunked() {
            c.share();
        }
    }

    /// What a copy of the run costs, against the fuel it saves replaying: a unit of fuel per
    /// `COPY_WEIGHT` elements a copy and the writes after it copy: the frames it copies, and
    /// per chunked container a count per chunk and the elements of the chunks written since
    /// the last copy, which the run's next writes to them copy again (`Chunks::cost`).
    fn elements(&mut self) -> u64 {
        let chunks: usize = self.chunked().iter().map(|c| c.cost()).sum();
        (self.k.len() + chunks).div_ceil(COPY_WEIGHT) as u64
    }

    /// What a copy made now keeps alive alone once the run moves on, in bytes: the chunks the
    /// run wrote since its last copy, which `share` hands it, with what their elements own, and
    /// what the copy allocates itself (each container's chunk table, the shadow index, the
    /// frames, answers, output and the `noalias` monitor's footprints); not the chunks an
    /// earlier copy shares, nor the payloads values share with the run (`Rc`). tests/copies.rs
    /// holds it to what dropping the copy frees once the run and every later copy are gone.
    fn bytes(&mut self) -> usize {
        use std::mem::{size_of, size_of_val};
        let chunked: usize = self.chunked().iter().map(|c| c.kept()).sum();
        let trace: usize = (self.trace.iter())
            .map(|t| size_of::<String>() + t.len())
            .sum();
        chunked
            + self.k.bytes()
            + self.na.bytes()
            + size_of_val(&self.made[..])
            + self.forced.bytes()
            + self.stdout.len()
            + trace
    }
}

impl Owns for Cell<'_> {}
impl Owns for Moves {}
impl Owns for ParGroup {}
impl Owns for Desc {}
impl Owns for FsNode {}

impl Owns for VecDeque<Value<'_>> {
    fn owned(&self) -> usize {
        self.capacity() * std::mem::size_of::<Value<'_>>()
    }
}

impl Owns for Sim<'_> {
    /// The frames of its stack while it is parked.
    fn owned(&self) -> usize {
        heap(&self.k.frames) + heap(&self.k.watched)
    }
}

/// What a call's callee names when no local shadows it, resolved once per call expression: a
/// built-in with its attributes.
#[derive(Clone, Copy)]
enum Callee<'p> {
    Builtin(Builtin, crate::syntax::Spec),
    Extern(&'p ExternDecl),
    Variant(&'p EnumDecl, &'p VariantDecl),
    Fn(&'p FnDecl),
    Unknown,
}

/// What a run reads again and again about one expression, decided at its first evaluation
/// (`Prepared::fact`): a call's callee, with the node it was resolved for and the frame argument
/// the check marked at it (`Index::frame_arg`), or an unsuffixed integer literal's width
/// (`Index::literal`). An `ExprId` names a position in an item's code, not one node: a row copy
/// keeps its base's ids with its names and capability lists rewritten (`fresh_item`,
/// src/surface/lower/rows.rs). So a fact the check's own tables key by id (a width, a frame
/// argument) is the id's, while one read off a name or a capability list (a callee) is the
/// node's, checked by address (`Prepared::callee`).
#[derive(Default)]
struct Fact<'p> {
    call: std::cell::OnceCell<(&'p Expr, Callee<'p>, Option<usize>)>,
    width: std::cell::OnceCell<Option<IntTy>>,
}

/// Facts about the program alone, shared by every run of one `explore`, filled on first use:
/// those about an expression in a table per item, indexed by `ExprId::local`; the others in
/// maps keyed by the address of the node or declaration they describe. It also keeps the
/// allocations each run leaves empty for the next.
struct Prepared<'p> {
    /// By item, a slot per expression it numbered (`ItemNodes::exprs`), once it runs.
    facts: Vec<std::cell::OnceCell<Box<[Fact<'p>]>>>,
    nodes: &'p [ItemNodes],
    /// The callees of calls whose `ExprId` another node's callee holds (`Prepared::callee`), by
    /// address.
    copied_calls: std::cell::RefCell<IdMap<usize, (Callee<'p>, Option<usize>)>>,
    /// `literal_slots` of each struct literal, by its field list.
    slots: std::cell::RefCell<IdMap<usize, Rc<[usize]>>>,
    /// `free_names` of each closure, by its body.
    free: std::cell::RefCell<IdMap<usize, Rc<[&'p str]>>>,
    /// `decl_needs_drop`'s answers, by declaration.
    needs_drop: std::cell::RefCell<IdMap<usize, bool>>,
    /// What each unit's or literal's written header asks of `region-identity`
    /// (`identity::Header`), by declaration (a closure by its body).
    headers: std::cell::RefCell<IdMap<usize, identity::Header>>,
    /// Whether each struct or enum declaration types a field at a region (`region-identity`),
    /// by the name naming it.
    fields_region: std::cell::RefCell<IdMap<usize, bool>>,
    /// Each bound expression resolved (`row.rs`), by the expression.
    bounds: std::cell::RefCell<IdMap<usize, Rc<crate::bound::Bound>>>,
    /// `check::Index::param_alias` of each parameter of a non-generic activation, by the
    /// parameter (`alias.rs`).
    aliases: std::cell::RefCell<IdMap<usize, crate::check::Alias>>,
    some: (&'p EnumDecl, &'p VariantDecl),
    none: (&'p EnumDecl, &'p VariantDecl),
    ok: (&'p EnumDecl, &'p VariantDecl),
    err: (&'p EnumDecl, &'p VariantDecl),
    /// The prelude `Ordering` variants, as the atomic ops read them.
    orderings: Vec<(&'p VariantDecl, AtomicOrd)>,
    spare: std::cell::Cell<Spare<'p>>,
    /// The function each run calls: `main`, or one test (`weir test`); `None` when absent.
    entry: Option<&'p FnDecl>,
    /// How its runs evaluate leaf operands, unless one has an observer (`M::steps`).
    steps: Steps,
}

/// Allocations a run leaves empty, with their capacity, for the next run of its `explore`.
/// Containers a checkpoint chunked leave none (`por::Chunks::take`).
#[derive(Default)]
struct Spare<'p> {
    k: Stack<'p>,
    cells: Vec<ArenaSlot<Cell<'p>>>,
    objs: Vec<ArenaSlot<Obj<'p>>>,
    index: IdMap<Loc, usize>,
    shadows: Vec<Shadow>,
}

impl<'p> Prepared<'p> {
    /// Runs start at `entry`: `main`, or a test of `weir test` (W-Root).
    fn new(idx: &Index<'p>, entry: &str) -> Self {
        let variant = |n| idx.variant(n).expect("a prelude variant");
        let orderings = (idx.enum_decl("Ordering").into_iter())
            .flat_map(|e| &e.variants)
            .filter_map(|v| AtomicOrd::from_name(&v.name).map(|o| (v, o)))
            .collect();
        Prepared {
            facts: (idx.program().items.iter())
                .map(|_| std::cell::OnceCell::new())
                .collect(),
            nodes: &idx.program().items,
            copied_calls: Default::default(),
            slots: Default::default(),
            free: Default::default(),
            needs_drop: Default::default(),
            headers: Default::default(),
            fields_region: Default::default(),
            bounds: Default::default(),
            aliases: Default::default(),
            some: variant("Some"),
            none: variant("None"),
            ok: variant("Ok"),
            err: variant("Err"),
            orderings,
            spare: Default::default(),
            entry: idx.fn_decl(entry),
            steps: Steps::Fused,
        }
    }

    /// The facts of expression `e`.
    #[inline]
    fn fact(&self, e: &Expr) -> &Fact<'p> {
        let item = e.id.item.index();
        let slots = self.facts[item].get_or_init(|| {
            let n = self.nodes[item].exprs as usize;
            std::iter::repeat_with(Fact::default).take(n).collect()
        });
        &slots[e.id.local as usize]
    }

    /// What call `e` of `name` calls, and its frame argument. A row-generic function's copies
    /// keep their base's `ExprId`s with their callees renamed (`surface::lower::rows`), so the
    /// fact holds the node it was resolved for, and another node of its id resolves by address.
    #[inline]
    fn callee(&self, idx: &Index<'p>, e: &'p Expr, name: &str) -> (Callee<'p>, Option<usize>) {
        match self.fact(e).call.get() {
            Some(&(at, c, frame)) if std::ptr::eq(at, e) => (c, frame),
            _ => self.resolve_callee(idx, e, name),
        }
    }

    /// `callee` of a call whose fact is unset, or holds another node's.
    fn resolve_callee(
        &self,
        idx: &Index<'p>,
        e: &'p Expr,
        name: &str,
    ) -> (Callee<'p>, Option<usize>) {
        let resolve = || {
            let c = if let Some(b) = Builtin::from_name(name) {
                Callee::Builtin(b, b.spec())
            } else if let Some(x) = idx.extern_decl(name) {
                Callee::Extern(x)
            } else if let Some((e, v)) = idx.variant(name) {
                Callee::Variant(e, v)
            } else if let Some(f) = idx.fn_decl(name) {
                Callee::Fn(f)
            } else {
                Callee::Unknown
            };
            (c, idx.frame_arg(e))
        };
        let &(at, c, frame) = self.fact(e).call.get_or_init(|| {
            let (c, frame) = resolve();
            (e, c, frame)
        });
        if std::ptr::eq(at, e) {
            return (c, frame);
        }
        let key = std::ptr::from_ref(e) as usize;
        *(self.copied_calls.borrow_mut().entry(key)).or_insert_with(resolve)
    }

    /// The width the check gave unsuffixed integer literal `e`.
    fn width(&self, idx: &Index<'p>, e: &Expr) -> Option<IntTy> {
        *self.fact(e).width.get_or_init(|| idx.literal(e))
    }

    /// `literal_slots(s, fields)`, once per literal expression `e`.
    fn slots(&self, e: &'p Expr, s: &StructDecl, fields: &[FieldInit]) -> R<Rc<[usize]>> {
        let key = std::ptr::from_ref(e) as usize;
        if let Some(sl) = self.slots.borrow().get(&key) {
            return Ok(sl.clone());
        }
        let sl: Rc<[usize]> = literal_slots(s, fields)?.into();
        self.slots.borrow_mut().insert(key, sl.clone());
        Ok(sl)
    }

    /// The names a closure body takes from its environment (`check::free_names`, the checker's
    /// captures), once per closure expression, sorted.
    fn free(&self, params: &'p [Param], body: &'p Block) -> Rc<[&'p str]> {
        let key = std::ptr::from_ref(body) as usize;
        if let Some(f) = self.free.borrow().get(&key) {
            return f.clone();
        }
        let binders = params.iter().map(|p| p.name.as_str());
        let mut f: Vec<&'p str> = crate::check::free_names(binders, body)
            .into_iter()
            .collect();
        f.sort_unstable();
        let f: Rc<[&'p str]> = f.into();
        self.free.borrow_mut().insert(key, f.clone());
        f
    }

    /// `Index::needs_drop` of the non-generic declaration keyed `key`, as `f` answers it the
    /// first time (`M::decl_needs_drop`).
    fn needs_drop(&self, key: usize, f: impl FnOnce() -> bool) -> bool {
        if let Some(&b) = self.needs_drop.borrow().get(&key) {
            return b;
        }
        let b = f();
        self.needs_drop.borrow_mut().insert(key, b);
        b
    }

    /// `M::fields_name_region` of the struct or enum named by the name keyed `key`, as `f`
    /// answers it the first time.
    fn fields_region(&self, key: usize, f: impl FnOnce() -> bool) -> bool {
        if let Some(&b) = self.fields_region.borrow().get(&key) {
            return b;
        }
        let b = f();
        self.fields_region.borrow_mut().insert(key, b);
        b
    }

    /// The `identity::Header` of the unit or literal declaration keyed `key`, as `f` answers it
    /// the first time.
    fn header(&self, key: usize, f: impl FnOnce() -> identity::Header) -> identity::Header {
        if let Some(&h) = self.headers.borrow().get(&key) {
            return h;
        }
        let h = f();
        self.headers.borrow_mut().insert(key, h);
        h
    }

    /// `check::Index::param_alias` of parameter `p` of a non-generic activation, as `f` answers
    /// it the first time (`alias.rs`).
    fn alias(&self, p: &Param, f: impl FnOnce() -> crate::check::Alias) -> crate::check::Alias {
        let key = std::ptr::from_ref(p) as usize;
        let cached = self.aliases.borrow().get(&key).copied();
        cached.unwrap_or_else(|| {
            let a = f();
            self.aliases.borrow_mut().insert(key, a);
            a
        })
    }

    /// The atomic ordering prelude variant `v` names, if it is an `Ordering`.
    fn ordering(&self, v: &VariantDecl) -> Option<AtomicOrd> {
        (self.orderings.iter())
            .find(|(d, _)| std::ptr::eq(*d, v))
            .map(|&(_, o)| o)
    }

    /// The containers a run starts with, over the allocations the last run left emptied
    /// (`Spare`): its frame stack, its cell and object arenas, recycling their slots when
    /// `recycle`, and its data-race monitor's shadows, all recording into `log`.
    #[allow(clippy::type_complexity)]
    fn reuse(
        &self,
        log: &Rc<Log>,
        recycle: bool,
    ) -> (Stack<'p>, Arena<Cell<'p>>, Arena<Obj<'p>>, Hb) {
        let spare = self.spare.take();
        let cells = Arena::new(Field::Cells, log, spare.cells, recycle);
        let objs = Arena::new(Field::Objs, log, spare.objs, recycle);
        (
            spare.k,
            cells,
            objs,
            Hb::new(log, spare.index, spare.shadows),
        )
    }

    /// Keeps a finished run's containers, emptied, for the next run (`M::finish`): `reuse`'s,
    /// handed back.
    fn keep(
        &self,
        k: &mut Stack<'p>,
        cells: &mut Arena<Cell<'p>>,
        objs: &mut Arena<Obj<'p>>,
        hb: &mut Hb,
    ) {
        k.clear();
        let (index, shadows) = hb.take_shadows();
        self.spare.set(Spare {
            k: std::mem::take(k),
            cells: cells.take(),
            objs: objs.take(),
            index,
            shadows,
        });
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A machine before its first step, at `span`, with no region yet, as `setup` says: it
    /// keeps sleep sets over `setup.sleep` when given one.
    fn new(
        idx: &'a Index<'p>,
        prep: &'t Prepared<'p>,
        limits: Limits,
        setup: Setup<'a, 't>,
        span: Span,
    ) -> Self {
        let log = Log::new(setup.sleep.is_some());
        let observed = setup.sink.is_some() || setup.walk.is_some() || setup.sleep.is_some();
        let (k, cells, objs, hb) = prep.reuse(&log, idx.checked());
        let (hand, reserve) = match setup.cancel {
            Some(_) => hand_of(limits.fuel),
            None => (limits.fuel, 0),
        };
        // A path's weak-memory answers replay under a budget of at least their `true`s, which
        // offers every weak choice point its exploration offered up to its last `true`.
        let weak = match &setup.forced {
            Answers::Path(p) => p.weak.iter().filter(|&&b| b).count() as u32,
            Answers::Made(_) => 0,
        };
        let left = limits.with(Rare::Weak, weak.max(limits.per_path[Rare::Weak as usize]));
        M {
            idx,
            k,
            cells,
            objs,
            insts: Tracked::new(Field::Insts, &log, Vec::new()),
            entered: Tracked::new(Field::Entries, &log, Vec::new()),
            regions: Tracked::new(Field::Regions, &log, Vec::new()),
            conts: Tracked::new(Field::Conts, &log, Vec::new()),
            queues: Tracked::new(Field::Queues, &log, Vec::new()),
            trace: Vec::new(),
            stdout: Vec::new(),
            left: Limits { fuel: hand, ..left },
            thread: 0,
            threads: 0,
            forced: setup.forced,
            made: Vec::new(),
            paused: Vec::new(),
            weakly: Vec::new(),
            chained: Vec::new(),
            executors: 0,
            pausing: None,
            effects: 0,
            unpaused: None,
            fixed: Vec::new(),
            classes: Outside(setup.classify.then(Vec::new)),
            notes: setup.explain.then(Vec::new),
            span,
            scopes: 0,
            helds: Tracked::new(Field::Helds, &log, Vec::new()),
            sink: Outside(setup.sink),
            steps: 0,
            cur_expr: None,
            point: None,
            releasing: None,
            walk: Outside(setup.walk),
            atomics: Tracked::new(Field::Atomics, &log, Vec::new()),
            mutexes: Tracked::new(Field::Mutexes, &log, Vec::new()),
            tables: Tracked::new(Field::Tables, &log, Vec::new()),
            sims: Tracked::new(
                Field::Sims,
                &log,
                vec![Sim {
                    k: Stack::default(),
                    mode: None,
                    thread: 0,
                    strand: Run::own(0),
                    state: SimState::Running,
                    asks: true,
                    point: None,
                    cpus: sched::CPUS,
                }],
            ),
            cur_sim: 0,
            woke: None,
            groups: Tracked::new(Field::Groups, &log, Vec::new()),
            fds: Tracked::new(Field::Fds, &log, Vec::new()),
            files: Tracked::new(Field::Files, &log, FsNode::tree(limits.world)),
            names_unsynced: Vec::new(),
            host_dirs: files::HostDirs::hold(limits.world),
            op_by: 0,
            device_clock: Tracked::new(Field::DeviceClock, &log, vec![0]),
            sleepers: Tracked::new(Field::Sleepers, &log, vec![0]),
            device_order: Tracked::new(Field::DeviceOrder, &log, vec![None]),
            device_entropy: Tracked::new(Field::DeviceEntropy, &log, vec![0]),
            inodes: Tracked::new(Field::Inodes, &log, vec![files::FIRST_INO]),
            raw: Tracked::new(Field::Raws, &log, Vec::new()),
            hb,
            sleep: Outside(setup.sleep.map(Sleep::new)),
            prep,
            uninit_made: false,
            owners_made: false,
            owing: None,
            byte_blocks: std::collections::HashMap::new(),
            bytes_homes: std::collections::HashMap::new(),
            homes: std::collections::HashMap::new(),
            array_views: std::collections::HashMap::new(),
            statics: std::collections::HashMap::new(),
            static_cells: std::collections::HashMap::new(),
            static_raws: std::collections::HashMap::new(),
            static_region: None,
            casts: std::collections::HashMap::new(),
            comptime: setup.comptime,
            cancel: setup.cancel,
            reserve,
            stepping: match observed {
                true => Steps::Plain,
                false => prep.steps,
            },
            mem: 0,
            acts: 0,
            stamp: 0,
            frozen: Default::default(),
            na: alias::Na::new(),
            via: std::cell::Cell::new(0),
            log,
        }
    }

    /// The interpreter's root supply of `main`'s foreign capability `cp` (W-Root clause 6): its
    /// effect's `model` handler, installed around `main` as a `with` installs it, over root
    /// capabilities of its own. With none, the run ends inconclusive: C is not interpreted.
    fn install_model(&mut self, cp: &CapParam) -> R<Id> {
        let handler = |role| self.idx.foreign_handler(&cp.effect, role);
        if handler(Foreign::Link).is_none() {
            return ill(format!(
                "the root supplies no `{}` for `main`'s `{}`",
                cp.effect, cp.name
            ));
        }
        let Some(model) = handler(Foreign::Model) else {
            return Err(Stop::Limit(Limit::Model));
        };
        let mut caps = Vec::new();
        for p in &model.caps {
            let args = self.cap_param_args(p, &None);
            let Some(r) = prelude::root(&p.effect, &args) else {
                return ill(format!(
                    "the root supplies no `{}` for model `{}`'s `{}`",
                    p.effect, model.name, p.name
                ));
            };
            caps.push(self.install_root(r, args, HEAP_REGION));
        }
        let id = self.install(model, Vec::new(), caps, Vec::new(), None)?;
        self.insts[id].stands_for = self.idx.linked_row(&cp.effect);
        Ok(id)
    }

    /// An instance of root handler `r` for `effect<args>`; an allocator serves `region`.
    fn install_root(&mut self, r: &'static RootHandler, args: Vec<Ty>, region: Id) -> Id {
        let effect = r.effect.name();
        let role = self.idx.role(effect);
        let mut inst = Inst::new(InstKind::Root(r), effect, role, args, Vec::new());
        inst.region = r.effect.serves_region().then_some(region);
        let id = self.push_inst(|_| inst);
        step!(
            self,
            StepKind::Install {
                inst: id,
                handler: effect,
                effect,
            }
        );
        id
    }

    /// Runs from `mode` until the stack empties, calling `at_step` before each step: a closure
    /// the compiler inlines, so a run with nothing to do there pays nothing (`M::run`).
    fn drive(
        &mut self,
        mut mode: Mode<'p>,
        mut at_step: impl FnMut(&mut Self, &Mode<'p>),
    ) -> R<Result<Value<'p>, Box<Unwind<'p>>>> {
        let max_frames = self.max_frames();
        loop {
            if self.k.len() > max_frames {
                return Err(Stop::Limit(Limit::Depth));
            }
            self.within_memory()?;
            debug_assert!(
                self.owing.is_none(),
                "a step left frees owed: a checkpoint taken now would run them twice"
            );
            at_step(self, &mode);
            mode = match mode {
                Mode::Eval(e, env) => {
                    self.tick()?;
                    self.span = e.span;
                    self.cur_expr = Some(e);
                    self.eval(e, env)?
                }
                Mode::Ret(v) if self.k.is_empty() => return Ok(Ok(v)),
                Mode::Ret(v) => self.ret_top(v)?,
                Mode::Unwind(u) => {
                    // A chunk given back through a clause goes first, under the task's frame.
                    if self.owing.is_some() {
                        Mode::Unwind(u)
                    } else {
                        match self.k.pop() {
                            None => return Ok(Err(u)),
                            Some(f) => self.unwind_frame(f, u)?,
                        }
                    }
                }
                Mode::Exit(x) => match self.k.pop() {
                    None => return ill(format!("`{}` outside any enclosing target", x.name())),
                    Some(f) => self.exit(f, x)?,
                },
                Mode::Again(b) => {
                    self.tick()?;
                    self.span = b.call.span;
                    self.cur_expr = Some(b.call);
                    self.sys_wait(*b)?
                }
            };
            // Most turns owe nothing: the owed frees are read, not taken (a copy and a store).
            if self.owing.is_some()
                && let Some(o) = self.owing.take()
            {
                mode = self.drain(o, Freed::Go(mode))?;
            }
            // An operand the next turn would evaluate, and the turn that returns its value to the
            // frame on top, run now as those turns would (`M::fused`): no observer sees between.
            while let Mode::Eval(e, env) = &mode
                && let Some(v) = self.fused(e, env, 0)?
            {
                mode = self.ret_top(v)?;
                if self.owing.is_some()
                    && let Some(o) = self.owing.take()
                {
                    mode = self.drain(o, Freed::Go(mode))?;
                }
            }
        }
    }

    /// The innermost block activation.
    fn current_scope(&self) -> Option<Id> {
        self.k.iter().rev().find_map(|f| match f {
            K::Stmts { scope, .. } | K::Tail { scope, .. } => Some(*scope),
            _ => None,
        })
    }

    /// Delivers `v` to the top frame: blocks, operand lists, `if`s, binary operators and loops
    /// go on to their next stage in place, as `ret` would pop and push them; `ret` pops.
    fn ret_top(&mut self, mut v: Value<'p>) -> R<Mode<'p>> {
        if let Some(K::Stmts {
            bind: None,
            b,
            next,
            ..
        }) = self.k.last()
        {
            let at = match next.checked_sub(1).map(|i| &b.stmts[i]) {
                Some(Stmt::Expr(e)) => Some(Site::At(e)),
                Some(Stmt::Let { .. }) | None => None,
            };
            self.dropped(at, "_", std::mem::replace(&mut v, Value::Unit))?;
            // A released owner's backing takes its chunks first; then the block goes on.
            if self.owing.is_some() {
                return Ok(Mode::Ret(Value::Unit));
            }
        }
        if let Some(K::Args(a)) = self.k.last_mut()
            && let Some(e) = a.ops.get(a.done.len() + 1)
        {
            if let Then::Perform(..) = a.then {
                let (then, k) = (a.then.clone(), a.done.len());
                self.hold_arg(&then, k, &mut v)?;
                let Some(K::Args(a)) = self.k.last_mut() else {
                    unreachable!("the operand list is still on top")
                };
                a.done.push(v);
                return Ok(Mode::Eval(e, a.env.clone()));
            }
            a.done.push(v);
            return Ok(Mode::Eval(e, a.env.clone()));
        }
        // `region-identity`: a `let` with a written type checks its value there.
        if let Some(K::Stmts {
            b,
            next,
            env,
            bind: Some(_),
            ..
        }) = self.k.last()
            && b.stmts.get(*next).is_some()
            && let Some(Stmt::Let { ty: Some(_), .. }) = b.stmts.get(next.wrapping_sub(1))
        {
            let (b, next, env) = (*b, *next, env.clone());
            self.identity_let(b, next, &env, &v)?;
        }
        if let Some(K::Stmts {
            b,
            next,
            env,
            cells,
            bind: pending,
            ..
        }) = self.k.last_mut()
            && let Some(s) = b.stmts.get(*next)
        {
            if let Some(n) = pending.take() {
                Self::bind_let(
                    &mut self.cells,
                    (self.prep, self.idx),
                    b,
                    *next,
                    env,
                    cells,
                    n,
                    v,
                );
            }
            let (name, e) = match s {
                Stmt::Let { name, init, .. } => (Some(name.as_str()), init),
                Stmt::Expr(e) => (None, e),
            };
            *next += 1;
            *pending = name;
            if let Stmt::Let { ty: Some(t), .. } = s
                && matches!(e.kind, ExprKind::Uninit)
            {
                // `let x: T = uninit;` evaluates nothing: the local is bound with no value yet.
                let v = Value::Uninit(Rc::new(subst_ty_env(t, env).into_owned()));
                self.uninit_made = true;
                return self.ret_top(v);
            }
            return Ok(Mode::Eval(e, env.clone()));
        }
        match self.k.last_mut() {
            Some(K::Stmts {
                b,
                env,
                cells,
                bind: None,
                scope,
                ..
            }) if b.tail.is_some() => {
                let (b, scope) = (*b, *scope);
                let (env, cells) = (std::mem::take(env), std::mem::take(cells));
                let end = Site::End(b);
                self.k.replace_top(K::Tail { cells, scope, end });
                return Ok(Mode::Eval(b.tail.as_ref().expect("a tail"), env));
            }
            Some(K::If { t, e, env }) => {
                let Value::Bool(c) = v else {
                    self.k.pop();
                    return ill("an `if` condition is not a `Bool`");
                };
                let (b, env) = (if c { *t } else { *e }, std::mem::take(env));
                let f = self.block_frame(b, env);
                self.k.replace_top(f);
                return Ok(Mode::Ret(Value::Unit));
            }
            Some(K::BinR { op, rhs, env }) => {
                let (op, rhs, env) = (*op, *rhs, std::mem::take(env));
                if let Err(e) = frames::number_operand(&v) {
                    self.k.pop();
                    return Err(e);
                }
                // The `K::BinL` that would be pushed takes this frame's place.
                return match self.fused(rhs, &env, 0)? {
                    Some(r) => {
                        self.k.pop();
                        Ok(Mode::Ret(self.bin(op, v, r)?))
                    }
                    None => {
                        self.k.replace_top(K::BinL { op, lhs: v });
                        Ok(Mode::Eval(rhs, env))
                    }
                };
            }
            // A scalar body value owns nothing to drop: the loop's next iteration starts.
            Some(K::Loop { body, env, .. }) if v.scalar() => {
                let (body, env) = (*body, env.clone());
                self.tick()?;
                let f = self.block_frame(body, env);
                self.k.push(f);
                return Ok(Mode::Ret(Value::Unit));
            }
            _ => {}
        }
        if self.owing.is_some() {
            return Ok(Mode::Ret(v));
        }
        let f = self.k.pop().expect("`drive` returns from an empty stack");
        self.ret(f, v)
    }

    /// Binds the value of `let` statement `next - 1` of `b` to `name` in a fresh cell of the
    /// block's `cells`.
    #[allow(clippy::too_many_arguments)]
    fn bind_let(
        arena: &mut Arena<Cell<'p>>,
        at: (&Prepared<'p>, &Index<'p>),
        b: &'p Block,
        next: usize,
        env: &mut Env<'p>,
        cells: &mut Vec<Id>,
        name: &'p str,
        v: Value<'p>,
    ) {
        let c = arena.push(Cell {
            name,
            val: Some(Self::let_value(at, b, next, v)),
            live: true,
            stamp: 0,
        });
        cells.push(c);
        *env = bind(env, name, Bind::Cell(c));
    }

    /// The value `let` statement `next - 1` of `b` binds, at its fixed-width annotation, or a
    /// closure carrying the envelope its `fn` annotation writes (`row::Envelope`).
    fn let_value(
        (prep, idx): (&Prepared<'p>, &Index<'p>),
        b: &'p Block,
        next: usize,
        v: Value<'p>,
    ) -> Value<'p> {
        match b.stmts.get(next.saturating_sub(1)) {
            Some(Stmt::Let {
                ty: Some(Ty::Fixed(it)),
                ..
            }) => Self::coerce_fixed(*it, v),
            Some(Stmt::Let { ty: Some(t), .. }) => match row::envelope_of(t) {
                Some(e) => prep.envelope(idx, e, v),
                None => v,
            },
            _ => v,
        }
    }

    fn tick(&mut self) -> R<()> {
        self.pay(1)
    }

    /// The frames the stack may hold: a turn that starts with more stops the run (`Limit::Depth`).
    fn max_frames(&self) -> usize {
        self.left.depth as usize * 16
    }

    /// Fuel for `n` units of work. Capturing and restoring a continuation copies its frames, so
    /// deep recursion that suspends at every level costs depth² frame moves on one path.
    fn pay(&mut self, n: u64) -> R<()> {
        match self.left.fuel.checked_sub(n) {
            Some(left) => {
                self.left.fuel = left;
                Ok(())
            }
            None => self.refill(n),
        }
    }

    /// `pay` past the hand: a cancelled run stops as out of fuel, an answer its waiter no longer
    /// reads; else `n` comes out of the hand and the reserve together, and the hand is refilled
    /// up to `POLL_FUEL`. A run with no reserve is out of fuel here, as its hand is all it has.
    #[cold]
    fn refill(&mut self, n: u64) -> R<()> {
        let cancelled = self
            .cancel
            .is_some_and(|c| c.load(std::sync::atomic::Ordering::Relaxed));
        let all = self.left.fuel + self.reserve;
        let left = match all.checked_sub(n) {
            Some(left) if !cancelled => left,
            _ => return Err(Stop::Limit(Limit::Fuel)),
        };
        (self.left.fuel, self.reserve) = hand_of(left);
        Ok(())
    }

    /// Fuel for an operation that allocates, zeroes or copies `n` bytes: a unit per
    /// `BYTES_PER_FUEL` beyond its step, so one unit cannot buy a megabyte of work.
    fn pay_bytes(&mut self, n: usize) -> R<()> {
        self.pay((n / BYTES_PER_FUEL) as u64)
    }

    /// The run holds no more than `MAX_MEMORY` live. Each step checks it, and an allocation
    /// larger than one step's (a raw allocation) checks before it is made.
    fn within_memory(&self) -> R<()> {
        if self.mem > MAX_MEMORY {
            return Err(Stop::Limit(Limit::Memory));
        }
        Ok(())
    }

    /// A ghost choice point: `coin()` and the scheduler's choices share one answer sequence, the
    /// pause points (`Choice::Pause`) another and the weak-memory choices a third, each answered
    /// by its own index (`CoinPath`, `Choice::space`). A budgeted one (`Choice::budget`) is
    /// offered while its budget lasts and its `true` spends one; but for a preemption, taken
    /// between transitions, that marks the running transition costly so the sleep sets neither
    /// commute it nor put it to sleep (`Log::mark_costly`).
    /// A pause's own note is its point's to make (`pause.rs`), which names the operation.
    fn choose(&mut self, what: Choice) -> bool {
        debug_assert!(self.owing.is_none(), "a choice made owing frees");
        self.effects += 1;
        if !self.can_choose(what) {
            return false;
        }
        let index = self.made.len();
        let space = what.space();
        let pause = space == Space::Pauses;
        let at = match space {
            Space::Pauses => self.paused.len(),
            Space::Weak => self.weakly.len(),
            Space::Coins => index - self.paused.len() - self.weakly.len(),
        };
        let b = match &self.forced {
            Answers::Made(f) => f.get(index),
            Answers::Path(p) => p.answers(space).get(at),
        };
        let b = b.copied().unwrap_or(false);
        self.made.push(b);
        if let Some(mut c) = self.classes.take() {
            c.push(self.choice_class(what));
            *self.classes = Some(c);
        }
        match space {
            Space::Pauses => self.paused.push(index),
            Space::Weak => self.weakly.push(index),
            Space::Coins => {}
        }
        step!(
            self,
            StepKind::Choice {
                index: at,
                what,
                value: b,
            }
        );
        if let Some(r) = what.budget().filter(|_| b) {
            self.left.per_path[r as usize] -= 1;
            if r != Rare::Preempt {
                self.log.mark_costly();
            }
        }
        if b && !pause && self.notes.is_some() {
            self.note_choice(index, what);
        }
        b
    }

    /// Whether choice point `what` is still offered: its per-path budget, if any, is not spent.
    fn can_choose(&self, what: Choice) -> bool {
        what.budget()
            .is_none_or(|r| self.left.per_path[r as usize] > 0)
    }

    /// One of `n > 0` options as a chain of `what` choices: the `i`th `true` picks option `i`,
    /// all `false` the last.
    fn pick(&mut self, what: Choice, n: usize) -> usize {
        (0..n - 1).find(|_| self.choose(what)).unwrap_or(n - 1)
    }

    /// `choice(n)`: one of `0..n` as a chain of `choice` answers, the `i`th `true` moving past
    /// option `i`, so the default path answers 0, `explore` meets `0..n` in order, and `coin()`
    /// is the two-way case. Every answer after the first continues the chain (`chained`): the
    /// choice deviates once, whichever option past 0 it takes.
    fn choose_below(&mut self, n: i64) -> i64 {
        let mut i = 0;
        while i + 1 < n {
            if i > 0 {
                self.chained.push(self.made.len());
            }
            if !self.choose(Choice::Arm) {
                break;
            }
            i += 1;
        }
        i
    }

    fn emit(&mut self, kind: StepKind<'_>) {
        let depth = self
            .k
            .iter()
            .filter(|f| {
                matches!(
                    f,
                    K::Call { .. } | K::Clause { .. } | K::DropBody { .. } | K::Finally { .. }
                )
            })
            .count();
        if let Some(sink) = self.sink.as_mut() {
            self.steps += 1;
            sink(&Step {
                n: self.steps,
                span: self.span,
                depth,
                thread: self.thread,
                kind,
            });
        }
    }

    /// Appends `text` to the outcome trace, and under a sink tells it as an `Event` of this
    /// strand at its clock: every entry a native run prints (an `event`, a `Signal` store, a
    /// `Stderr` write, a fatal's message) is one the `par` membership check orders.
    fn trace_entry(&mut self, text: String) {
        if self.sink.is_some() {
            let (strand, clock) = (self.hb.here().strand, self.hb.now());
            self.emit(StepKind::Event {
                text: &text,
                strand,
                clock: &clock,
            });
        }
        self.trace.push(text);
    }

    /// The end of instance `i`'s `finally` block, where its value is dropped.
    fn finally_end(&self, i: Id) -> Option<Site<'p>> {
        match &self.insts.peek(i).kind {
            InstKind::User { decl, .. } => decl.finally.as_ref().map(Site::value_of),
            InstKind::Root(_) | InstKind::Region(_) => None,
        }
    }

    /// The handler name of instance `i`, as a step shows it.
    fn inst_name(&self, i: Id) -> &'p str {
        match &self.insts[i].kind {
            InstKind::Root(r) => r.effect.name(),
            InstKind::User { decl, .. } => &decl.name,
            InstKind::Region(_) => "<region>",
        }
    }

    /// The kind instance `i` declares for `op`; region ops have no declaration.
    fn op_kind(&self, i: Id, op: &str) -> Option<Kind> {
        match &self.insts[i].kind {
            InstKind::Root(r) => r.kinds.iter().find(|(o, _)| *o == op).map(|(_, k)| *k),
            InstKind::User { decl, .. } => decl.clauses.iter().find(|c| c.op == op).map(|c| c.kind),
            InstKind::Region(_) => None,
        }
    }

    fn clause_frame(&self, inst: Id, op: &'p str) -> Frame<'p> {
        Frame::Clause {
            inst,
            handler: self.inst_name(inst),
            op,
            kind: self.op_kind(inst, op).unwrap_or(Kind::Tail),
        }
    }

    /// Pops frame `f` off an unwind; in a walked run, the code under an activation's bottom
    /// frame then takes the abort at its own point (`crossing`). Leaving a `with` takes effect
    /// before its `finally` runs as cleanup, which keeps the pending abort.
    fn unwind_frame(&mut self, f: K<'p>, mut u: Box<Unwind<'p>>) -> R<Mode<'p>> {
        let crossing = match *self.walk {
            Some(_) => self.crossing(&f),
            None => Crossing::Inside,
        };
        if let Crossing::Outer(..) = crossing {
            u.sites.cross(crossing);
            return self.unwind(f, u);
        }
        Ok(match self.unwind(f, u)? {
            Mode::Unwind(mut u) => {
                u.sites.cross(crossing);
                Mode::Unwind(u)
            }
            m => m,
        })
    }

    /// Starts unwinding to `u.target`. A raise or `abort` is edge `A` of each bounded extent it
    /// leaves (`row.rs`); a cancel unwinds frames a suspension already took out of theirs.
    fn abort(&mut self, u: Unwind<'p>) -> R<Mode<'p>> {
        if !matches!(u.payload, Payload::Cancel) {
            self.row_edge(u.target, crate::bound::EdgeKind::A, || {
                format!("`{}` to `{}`", u.name(), self.inst_name(u.target))
            })?;
        }
        step!(
            self,
            StepKind::Abort {
                payload: u.name(),
                target: u.target,
                handler: self.inst_name(u.target),
            }
        );
        Ok(Mode::Unwind(Box::new(u)))
    }

    fn show(&self, v: &Value<'p>) -> String {
        match v {
            Value::Unit => "()".into(),
            Value::Int(n) => n.to_string(),
            Value::Fd(f) => format!("fd {}", f + 3),
            Value::Group(_, g) => format!("group {g}"),
            Value::Fixed(_, n) => n.to_string(),
            Value::Float(ft, b) => crate::float::display(*ft, *b),
            Value::Simd(lane, xs) => {
                let shown: Vec<String> = (xs.iter())
                    .map(|x| match lane {
                        Lane::Int(_) => x.to_string(),
                        Lane::Float(ft) => crate::float::display(*ft, *x as u64),
                    })
                    .collect();
                format!("[{}]", shown.join(", "))
            }
            Value::Mask(_, m) => {
                let shown: Vec<String> = m.iter().map(bool::to_string).collect();
                format!("[{}]", shown.join(", "))
            }
            Value::Bool(b) => b.to_string(),
            Value::Char(c) => format!("'{}'", crate::syntax::encode_char(*c)),
            Value::Str(s) => format!("{s:?}"),
            Value::Obj(o) => match self.objs[*o].kind {
                ObjKind::Variant(_, v) if self.objs[*o].fields.is_empty() => v.name.clone(),
                ObjKind::Variant(_, v) => format!("{}(..)", v.name),
                // Each element as it shows alone (R-Array); none is ever moved out.
                ObjKind::Array(..) => {
                    let obj = &self.objs[*o];
                    let shown: Vec<String> = (0..obj.arity())
                        .map(|i| {
                            obj.elem(i)
                                .map_or_else(|| "<moved>".into(), |x| self.show(x))
                        })
                        .collect();
                    format!("[{}]", shown.join(", "))
                }
                kind => format!("{} {{ .. }}", kind.name()),
            },
            Value::Ref(..) => "<ref>".into(),
            Value::Rc(o) => self.objs[*o].kind.name().into(),
            Value::Closure(_) => "<closure>".into(),
            Value::Cont(_) => "<cont>".into(),
            Value::Queue(_) => "<queue>".into(),
            Value::Owner(_) => "<region>".into(),
            Value::Waker(..) => "<waker>".into(),
            Value::Atomic(_) => "<atomic>".into(),
            Value::Mutex(_) => "<mutex>".into(),
            Value::Slots(_) => "<slots>".into(),
            Value::Gen(..) => "<gen>".into(),
            Value::Ptr { .. } => "<ptr>".into(),
            Value::Mem { .. } => "<mem>".into(),
            Value::Uninit(t) => format!("uninit {t}"),
        }
    }

    // ------------------------------------------------------------ control helpers

    fn block(&mut self, b: &'p Block, env: Env<'p>) -> Mode<'p> {
        let f = self.block_frame(b, env);
        self.k.push(f);
        Mode::Ret(Value::Unit)
    }

    /// The frame of a new activation of block `b` in `env`.
    fn block_frame(&mut self, b: &'p Block, env: Env<'p>) -> K<'p> {
        self.scopes += 1;
        K::Stmts {
            b,
            next: 0,
            env,
            cells: Vec::new(),
            bind: None,
            scope: self.scopes,
        }
    }

    /// Evaluates the operands `ops` of `at`, then runs its transfer `then` on their values. The
    /// leading leaves are fused (`M::fused`) under the `K::Args` frame the plain machine pushes
    /// for them, which is pushed only for an operand that takes a turn of its own.
    fn args(
        &mut self,
        at: &'p Expr,
        ops: Operands<'p>,
        env: Env<'p>,
        then: Then<'p>,
    ) -> R<Mode<'p>> {
        let mut done = Vals::with_capacity(ops.len());
        while let Some(e) = ops.get(done.len()) {
            let Some(mut v) = self.fused(e, &env, 1)? else {
                self.k.push(K::Args(Box::new(ArgFrame {
                    at,
                    ops,
                    done,
                    env: env.clone(),
                    then,
                })));
                return Ok(Mode::Eval(e, env));
            };
            self.hold_arg(&then, done.len(), &mut v)?;
            done.push(v);
        }
        self.then(at, then, done, env)
    }

    /// Binds `params` to `vals`; a count mismatch is ill-formed (W-Arity). A closure handed for
    /// a parameter typed `env B` carries it (`row::Envelope`).
    fn bind_params(
        &mut self,
        mut env: Env<'p>,
        params: &'p [Param],
        mut vals: Vals<'p>,
    ) -> R<(Env<'p>, Vec<Id>)> {
        if params.len() != vals.len() {
            return ill(format!(
                "{} arguments for {} parameters",
                vals.len(),
                params.len()
            ));
        }
        self.envelope_args(params, &mut vals);
        let mut cells = Vec::with_capacity(params.len());
        for (p, v) in params.iter().zip(vals) {
            let c = self.new_cell(&p.name, v);
            cells.push(c);
            env = bind(&env, &p.name, Bind::Cell(c));
        }
        Ok((env, cells))
    }

    fn call_fn(&mut self, f: &'p FnDecl, targs: Vec<Ty>, caps: Ids, vals: Vals<'p>) -> R<Mode<'p>> {
        if f.caps.len() != caps.len() {
            return ill(format!(
                "`{}` takes {} capabilities, given {}",
                f.name,
                f.caps.len(),
                caps.len()
            ));
        }
        let env = type_env(cap_env(&f.caps, caps.iter().copied()), &f.tparams, targs);
        let (env, cells) = self.bind_params(env, &f.params, vals)?;
        self.check_entry_facts(f, &cells)?;
        self.na_enter(&f.params, &cells, &env, &f.name);
        let u = identity::Entered {
            name: &f.name,
            rparams: identity::region_params(&f.tparams),
            cparams: &f.caps,
            caps: &caps,
            params: &f.params,
            own_ambient: true,
            handler: false,
        };
        let key = std::ptr::from_ref(f).addr();
        let (env, ret) = self.identity_call(key, &u, &cells, env, &f.ret)?;
        let bound = self.fn_bound(f);
        let at = self.k.len();
        let mode = self.enter_fn(&f.name, cells, None, &f.body, env, false, None, bound);
        if let Some(t) = ret
            && let Some(K::Call { rare, .. }) = self.k.get_mut(at)
        {
            rare.get_or_insert_default().identity = Some(t);
        }
        Ok(mode)
    }

    /// R-EntryFact at run time: each declared entry fact of `f` holds of the arguments bound to
    /// `cells`, the facts the checker assumed in the body. A false one fires the `fact` monitor.
    fn check_entry_facts(&self, f: &'p FnDecl, cells: &[Id]) -> R<()> {
        // A side's parameter path value (`None` for a constant term) and its full value.
        let side = |t: &'p FactTerm| -> R<(Option<i128>, i128)> {
            let Some(k) = t.constant() else {
                return ill(format!("`{t}` has no value"));
            };
            let x = self.fact_term(f, cells, t)?;
            Ok((x, x.unwrap_or(0) + k))
        };
        for r in &f.requires {
            let ((xa, a), (xb, b)) = (side(&r.lhs)?, side(&r.rhs)?);
            let holds = match r.op {
                FactOp::Lt => a < b,
                FactOp::Le => a <= b,
                FactOp::Gt => a > b,
                FactOp::Ge => a >= b,
                FactOp::Eq => a == b,
                FactOp::Ne => a != b,
            };
            if holds {
                continue;
            }
            let mut shown: Vec<(String, i128)> = Vec::new();
            for (t, x) in [(&r.lhs, xa), (&r.rhs, xb)] {
                if let Some(x) = x {
                    let name = t.path.join(".");
                    if !shown.iter().any(|(n, _)| *n == name) {
                        shown.push((name, x));
                    }
                }
            }
            let vals: Vec<String> = shown.iter().map(|(n, x)| format!("{n} = {x}")).collect();
            let at = if vals.is_empty() {
                String::new()
            } else {
                format!(" ({})", vals.join(", "))
            };
            let atom = crate::print::require_text(r);
            return viol(
                Monitor::Fact,
                format!("`{}` entered with `{atom}` false{at}", f.name),
            );
        }
        Ok(())
    }

    /// The value of the parameter path an entry-fact term names, offset not added; `None` for a
    /// constant term.
    fn fact_term(&self, f: &'p FnDecl, cells: &[Id], t: &'p FactTerm) -> R<Option<i128>> {
        let Some((root, fields)) = t.path.split_first() else {
            return Ok(None);
        };
        let Some(idx) = f.params.iter().position(|p| &p.name == root) else {
            return ill(format!("entry fact names `{root}`, not a parameter"));
        };
        let field_place = |fields: &'p [String]| Place {
            root: Root::Cell(cells[idx]),
            path: fields.iter().map(|s| PathStep::Field(s.as_str())).collect(),
            via: 0,
        };
        // A `Str`'s `len` is no field: the checker's `len_term` reads it as `str_len` does, so
        // the monitor must too. A view's `len` is its own field path (`walk_in`).
        if let Some((last, prefix)) = fields.split_last()
            && last == "len"
            && let Some(n) = self.byte_len(&self.peek(&field_place(prefix))?)?
        {
            return Ok(Some(n as i128));
        }
        match self.peek(&field_place(fields))? {
            Value::Int(x) => Ok(Some(i128::from(x))),
            Value::Fixed(_, x) => Ok(Some(x)),
            _ => ill("entry fact over a non-integer"),
        }
    }

    /// The closure of a `dyn` box `v` (the box, or a borrow of it), which must be live. A call
    /// through a borrow is a use of it: its walk sees the box written since a shared borrow of
    /// it was taken (frozen-referent).
    fn dyn_closure(&mut self, v: Value<'p>) -> R<(Shared<Closure<'p>>, Id)> {
        let v = match v {
            // Calling through a borrow neither moves nor copies the box.
            Value::Ref(p, a) => {
                self.walk_through(&p, a)?;
                self.peek(&p)?
            }
            v => v,
        };
        let Value::Obj(o) = v else {
            return ill("a call of a value that is not callable");
        };
        self.check_obj(o)?;
        match (self.objs[o].kind, self.objs[o].fields.first()) {
            (ObjKind::Dyn, Some(Some(Value::Closure(cl)))) => Ok((cl.clone(), o)),
            _ => ill("a call of a value that is not callable"),
        }
    }

    /// Runs an `on_abort` guard in `env`: its block, or its value's canonical consumer
    /// (R-OnAbort clause 5). The caller has pushed the `K::Cleanup` it returns to.
    fn run_guard(&mut self, guard: &'p Guard, env: Env<'p>) -> R<Mode<'p>> {
        match guard {
            Guard::Block(b) => {
                step!(self, StepKind::Guard { consumer: None });
                Ok(self.block(b, env))
            }
            Guard::Canonical(x, _) => {
                let v = self.take_var(&env, x)?;
                let (consumer, targs) = match v {
                    Value::Obj(o) => match self.objs[o].kind {
                        ObjKind::Struct(s) => (
                            s.on_abort.as_deref().and_then(|n| self.idx.fn_decl(n)),
                            self.objs[o].targs.clone(),
                        ),
                        _ => (None, Vec::new()),
                    },
                    _ => (None, Vec::new()),
                };
                let Some(g) = consumer else {
                    return ill(format!(
                        "`{x}` has no canonical consumer for its `on_abort` guard"
                    ));
                };
                // The consumer is called at the struct's arguments, so they instantiate its own
                // type parameters, whatever the struct's are spelled (R-Canonical).
                let tenv = type_env(None, &g.tparams, targs.iter().cloned());
                let mut caps = Ids::with_capacity(g.caps.len());
                for p in &g.caps {
                    let args = self.cap_param_args(p, &tenv);
                    let Some(c) = self.cap_by_effect(&env, &p.effect, &args) else {
                        let eff = crate::syntax::fmt_effect(&p.effect, &args);
                        return viol(
                            Monitor::Ambient,
                            format!(
                                "the canonical consumer `{}` uses `{eff}`, and none is in scope",
                                g.name
                            ),
                        );
                    };
                    caps.push(c);
                }
                step!(
                    self,
                    StepKind::Guard {
                        consumer: Some(&g.name),
                    }
                );
                self.call_fn(g, targs, caps, Vals::one(v))
            }
        }
    }

    fn call_closure(
        &mut self,
        c: &Closure<'p>,
        caps: Ids,
        vals: Vals<'p>,
        inline: bool,
    ) -> R<Mode<'p>> {
        if c.caps.len() != caps.len() {
            return ill(format!(
                "closure takes {} capabilities, given {}",
                c.caps.len(),
                caps.len()
            ));
        }
        let bound = self.closure_bound(c, &caps);
        let mut env = c.env.clone();
        for (p, &id) in c.caps.iter().zip(caps.iter()) {
            env = bind(&env, &p.name, Bind::Cap(id));
        }
        let (env, mut cells) = self.bind_params(env, c.params, vals)?;
        let u = identity::Entered {
            name: "<closure>",
            rparams: c.rparams.iter().map(String::as_str).collect(),
            cparams: c.caps,
            caps: &caps,
            params: c.params,
            own_ambient: false,
            handler: false,
        };
        let key = std::ptr::from_ref(c.body).addr();
        let (env, ret) = self.identity_call(key, &u, &cells, env, c.ret)?;
        // A task's moved captures are locals of its body: they end where it returns.
        if let Some(h) = &c.held {
            self.moves_called(h)?;
            cells.splice(0..0, h.cells.iter().map(|&(cell, _)| cell));
        }
        let at = self.k.len();
        let mode = self.enter_fn(
            "<closure>",
            cells,
            None,
            c.body,
            env,
            inline,
            c.made_in,
            bound,
        );
        if let Some(K::Call { vouched, rare, .. }) = self.k.get_mut(at) {
            *vouched = c.foreign;
            if let Some(t) = ret {
                rare.get_or_insert_default().identity = Some(t);
            }
        }
        Ok(mode)
    }

    /// A call of `h`'s literal takes its moved cells as its body's locals; a second call would
    /// end them twice.
    fn moves_called(&mut self, h: &Held<'p>) -> R<()> {
        match self.helds[h.lit] {
            Moves::Literal | Moves::Task => {
                self.helds[h.lit] = Moves::Spent;
                Ok(())
            }
            Moves::Spent => viol(
                Monitor::ObjectLiveness,
                "a `held` closure is called after its moved captures were spent",
            ),
        }
    }

    /// `task(f)` of `h`'s literal: the task owns its moved cells now, not the literal's handles.
    pub(super) fn moves_tasked(&mut self, h: &Held<'p>) {
        match self.helds[h.lit] {
            Moves::Literal => self.helds[h.lit] = Moves::Task,
            Moves::Task | Moves::Spent => {}
        }
    }

    /// The moved cells of `h`'s literal a drop of one of its handles ends: all while the literal
    /// owns them, none once a task or a call does or they ended.
    pub(super) fn moves_dropped(&mut self, h: &Held<'p>) -> Vec<Id> {
        match self.helds[h.lit] {
            Moves::Literal => self.moves_spent(h),
            Moves::Task | Moves::Spent => Vec::new(),
        }
    }

    /// The moved cells of `h`'s literal the cancel of its task before it started ends, after
    /// their guards: none once a call took them or they ended.
    pub(super) fn moves_cancelled(&mut self, h: &Held<'p>) -> Vec<Id> {
        match self.helds[h.lit] {
            Moves::Literal | Moves::Task => self.moves_spent(h),
            Moves::Spent => Vec::new(),
        }
    }

    fn moves_spent(&mut self, h: &Held<'p>) -> Vec<Id> {
        self.helds[h.lit] = Moves::Spent;
        h.cells.iter().map(|&(cell, _)| cell).collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn enter_fn(
        &mut self,
        name: &'p str,
        cells: Vec<Id>,
        foreign: Option<Abi>,
        body: &'p Block,
        env: Env<'p>,
        inline: bool,
        made_in: Option<Id>,
        bound: Option<Bounded<'p>>,
    ) -> Mode<'p> {
        step!(self, StepKind::Enter(Frame::Fn(name)));
        self.k.push(K::Call {
            name,
            cells,
            foreign,
            site: self.point,
            body,
            inline,
            made_in,
            pause: false,
            vouched: foreign.is_some(),
            rare: ActRare::boxed(bound, None),
        });
        self.block(body, env)
    }

    /// Installs the instance `f` builds from its id, with no clause entered yet, inside the
    /// bounded activations on the stack.
    fn push_inst(&mut self, f: impl FnOnce(Id) -> Inst<'p>) -> Id {
        self.entered.push(0);
        let within = self.bounded_acts();
        self.insts.push_with(|i| Inst { within, ..f(i) })
    }

    /// Sets `i`'s receiver loan, writing only a change: a `shared` instance's stays `false`, so
    /// resumes into its clauses on two threads do not conflict over it.
    fn set_loan(&mut self, i: Id, loan: bool) {
        if self.insts[i].loan != loan {
            self.insts[i].loan = loan;
        }
    }

    fn handler_env(&self, i: Id) -> Env<'p> {
        let InstKind::User { env, .. } = &self.insts[i].kind else {
            panic!("a user handler");
        };
        env.clone()
    }

    /// Entering a clause of an exclusive instance while another clause holds its loan.
    fn check_loan(&self, i: Id, op: &str) -> R<()> {
        if let InstKind::User { decl, .. } = &self.insts[i].kind
            && decl.exclusive_state()
            && self.insts[i].loan
        {
            return viol(
                Monitor::ReceiverLoan,
                format!(
                    "clause `{op}` of `{}` entered while another clause holds the receiver loan",
                    decl.name
                ),
            );
        }
        Ok(())
    }

    /// Runs clause `cl` of instance `i`; an exclusive receiver's takes the instance's loan.
    fn call_clause(
        &mut self,
        i: Id,
        cl: &'p Clause,
        args: Vec<Value<'p>>,
        cont: Option<Id>,
        frame: Option<FrameChunk>,
    ) -> R<Mode<'p>> {
        let InstKind::User { decl, .. } = &self.insts[i].kind else {
            panic!("root instances have no Core W clauses");
        };
        let excl = decl.exclusive_state();
        if excl {
            self.check_loan(i, &cl.op)?;
            self.insts[i].loan = true;
        }
        // An entry takes a stamp of its own, so a borrow taken before it has an earlier one.
        self.stamp += 1;
        *self.entered.commuting_mut(i) = self.stamp;
        let env = self.handler_env(i);
        let (mut env, mut cells) = self.bind_params(env, &cl.params, Vals::from(args))?;
        // Native code marks a clause's parameters only when it holds no continuation.
        if cl.cont.is_none() {
            self.na_enter(&cl.params, &cells, &env, &cl.op);
        }
        if let (Some(k), Some(c)) = (&cl.cont, cont) {
            let id = self.new_cell(k, Value::Cont(c));
            cells.push(id);
            env = bind(&env, k, Bind::Cell(id));
        }
        step!(self, StepKind::Enter(self.clause_frame(i, &cl.op)));
        let bound = self.clause_bound(i, cl);
        self.k.push(K::Clause {
            inst: i,
            op: &cl.op,
            cells,
            excl,
            site: self.point,
            captured: cont,
            rare: ActRare::boxed(bound, frame),
        });
        Ok(self.block(&cl.body, env))
    }

    /// The `Alloc` instance a clause of user instance `i` entered now takes its frame chunk
    /// from: one whose body a clause's drive outside its tail position resumed or cancelled
    /// suspends on `i` again, the clause running above the driving one (R-FrameAlloc clauses 6
    /// and 8), as native code calls it from that drive's loop. A tail drive goes back to the
    /// loop that ran its clause, so the test looks below that clause; a `finally`'s drive, the
    /// `with`'s own loop and a task's base take none.
    fn nested_clause_cap(&self, i: Id) -> Option<Id> {
        // The walk below finds a frame only at a nesting drive: a program with none skips it.
        if !self.idx.any_nesting_drive() {
            return None;
        }
        let mut top = self.k.len();
        loop {
            match self.k[..top].last()? {
                K::ResumeRet {
                    inst,
                    site: Some(s),
                    ..
                } if *inst == i => {
                    if self.idx.nesting_drive(s) {
                        return self.frame_cap(i);
                    }
                    if !self.idx.tail_drive(s) {
                        return None;
                    }
                    top = (self.k[..top].iter())
                        .rposition(|f| matches!(f, K::Clause { inst, .. } if *inst == i))?;
                }
                _ => return None,
            }
        }
    }

    /// `resume` or `cancel` (`at`) of continuation `c`. One in its clause's tail position
    /// (`Index::tail_drive`, the trampoline of core.md §1.3) ends the clause first: its blocks'
    /// locals end before the continuation runs, and the chunk
    /// a nested run took goes back after them (core.md §4, R-FrameAlloc clause 7), as native
    /// code's clause returns to its delimiter's loop. The clause's own frame, holding only its
    /// parameters, stays under the continuation as under any drive. A spent continuation fires
    /// the resume monitor here, at its drive.
    pub(super) fn drive_cont(&mut self, c: Id, v: Option<Value<'p>>, at: &'p Expr) -> R<Mode<'p>> {
        if self.idx.tail_drive(at)
            && matches!(self.conts[c].state, ContState::Fresh(_))
            && let Some(i) = self.k.iter().rposition(|f| matches!(f, K::Clause { .. }))
        {
            let above = self.k.split_off(i + 1);
            self.k.push(K::TailDrive { cont: c, v, at });
            self.k.extend(above);
            return Ok(Mode::Ret(Value::Unit));
        }
        self.drive_now(c, v)
    }

    /// The drive itself, at a `resume` or `cancel` or, for a tail one, once its clause's blocks
    /// have ended. A `cancel` (`v` none) of a suspension inside `shield` halts: the checker gave
    /// that suspension no A edge. A device op's cancel, which the completion's wrapper takes, is
    /// no such `cancel` (`K::Complete`).
    fn drive_now(&mut self, c: Id, v: Option<Value<'p>>) -> R<Mode<'p>> {
        let shielded = matches!(&self.conts[c].state,
            ContState::Fresh(fs) if fs.iter().any(|f| matches!(f, K::Shield)));
        if v.is_none() && shielded {
            return Err(Stop::Halt("cancel of a suspension inside `shield`".into()));
        }
        self.resume_cont(c, v)
    }

    fn resume_cont(&mut self, c: Id, v: Option<Value<'p>>) -> R<Mode<'p>> {
        let inst = self.conts[c].inst;
        // A drive in its clause's tail position needs no frame of the clause past it
        // (R-FrameAlloc clause 7): its chunk goes back now, as native code's clause returns to
        // the loop that drives on.
        if self.point.is_some_and(|s| self.idx.tail_drive(s))
            && let Some(at) =
                (self.k.iter()).rposition(|f| matches!(f, K::Clause { inst: i, .. } if *i == inst))
            && let Some(K::Clause { rare: Some(r), .. }) = self.k.get_mut(at)
            && let Some(f) = r.frame.take()
        {
            self.frame_give(f)?;
        }
        if let Some(o) = self.owing.take() {
            return self.drain(o, Freed::Resume { cont: c, v });
        }
        // A pause is no suspension, so no point a cancel lands at: the task runs on to its next
        // suspension, where its executor cancels it (systems.md §21.17).
        let cancel = v.is_none();
        let v = match v {
            None if self.paused_cont(c) => Some(Value::Unit),
            v => v,
        };
        step!(
            self,
            if v.is_some() {
                StepKind::Resume { cont: c, inst }
            } else {
                StepKind::Cancel { cont: c, inst }
            }
        );
        let spent = if v.is_some() {
            ContState::Resumed
        } else {
            ContState::Cancelled
        };
        let mut frames = match std::mem::replace(&mut self.conts[c].state, spent) {
            ContState::Fresh(frames) => frames,
            ContState::Resumed => return viol(Monitor::Resume, "a continuation is resumed twice"),
            ContState::Cancelled => {
                return viol(Monitor::Resume, "a continuation is resumed after cancel");
            }
        };
        self.pay(frames.len() as u64)?;
        let clock = std::mem::take(&mut self.conts[c].clock);
        let back = self.enter_cont(c, clock, &mut frames)?;
        let loan = self.insts[inst].loan;
        self.set_loan(inst, false);
        // Where the continuation runs (R-Migrate clauses 3 and 11): a moved one on a fresh
        // thread; one a `strict` clause resumes without moving, where the clause runs; any other
        // where it was captured, unless its clause moved since it started on its `with`'s thread
        // (`Cont::home`), when it runs where the clause now runs. The resumer gets its thread
        // back where the continuation returns (`ResumeRet`). Frames below a `with` never move by
        // themselves: when the continuation changes threads, the resumers and `with` exits inside
        // it (an inner `ResumeRet`, a `WithOuter`) run there, since they move with it.
        let moves = std::mem::take(&mut self.conts[c].moves);
        let strict = matches!(&self.insts[inst].kind,
            InstKind::User { decl, .. } if decl.attrs.policy == Policy::Strict);
        let here = if moves {
            self.fresh_thread()
        } else if strict || self.thread != self.conts[c].home {
            self.thread
        } else {
            self.conts[c].thread
        };
        if here != self.conts[c].thread {
            for f in frames.iter_mut() {
                if let K::ResumeRet { thread, .. } | K::WithOuter { thread, .. } = f {
                    *thread = here;
                }
            }
        }
        self.k.push(K::ResumeRet {
            inst,
            loan,
            cancel,
            back,
            end: None,
            site: self.point,
            thread: self.thread,
        });
        self.k.extend(frames);
        self.set_thread(here);
        if let Some(v) = &v
            && let Some(ExprKind::Perform { op, .. }) = self.conts[c].site.map(|e| &e.kind)
        {
            self.identity_op(inst, op, None, v)?;
        }
        let m = match v {
            Some(v) => Mode::Ret(v),
            // A cancel starts unwinding the resumed frames at the suspension they were captured
            // at.
            None => self.abort(Unwind {
                target: inst,
                payload: Payload::Cancel,
                sites: Sites::at(self.conts[c].site),
            })?,
        };
        self.yield_point(m)
    }

    /// `resume` or `cancel` of continuation `c`, whose capture (and, for a task, readying)
    /// released `clock`, its `frames` about to run: the code it resumes runs where the
    /// data-race monitor says (`Hb::resume`). A strand it starts is paid as a fork is, and when
    /// it continues a task strand the continuation was captured on, its frames go with it: an
    /// inner `resume` made on that strand returns to the new one, and a device completion's
    /// continuation, which carries the strand its wrapper does, runs there. Returns where the
    /// resumer runs.
    fn enter_cont(&mut self, c: Id, clock: Clock, frames: &mut [K<'p>]) -> R<Run> {
        let back = self.hb.here();
        let (taken, strand) = (self.conts[c].taken, self.conts[c].strand);
        let s = match self.hb.resume(taken, strand, clock) {
            Resumed::Stays => return Ok(back),
            Resumed::Took(s) => s,
            Resumed::Started { strand: n, from } => {
                self.pay(n as u64)?;
                if let Some(s) = from {
                    for f in frames {
                        match f {
                            K::ResumeRet { back, .. } if back.strand == s => back.strand = n,
                            K::Complete { k, .. } => self.conts[*k].strand = Some(n),
                            _ => {}
                        }
                    }
                }
                n
            }
        };
        self.hb.enter(s);
        Ok(back)
    }

    /// `resume` returns to the resumer, which runs at `back` again (`Hb::leave`) and on its own
    /// `thread`, which a moved continuation (`Cont::moves`) left. A task's end that the frame
    /// records (`end`, its table, `M::base_ended`) first releases into the table's `done` clock
    /// of the simulated thread running it, which `acquire_done` reads.
    fn leave_cont(&mut self, back: Run, end: Option<Id>, thread: Thread) {
        let done = end.map(|t| self.tables.parts_mut(t).done.get_mut(self.cur_sim));
        self.hb.leave(back, done);
        self.set_thread(thread);
    }

    fn take_cont(&mut self, env: &Env<'_>, k: &str) -> R<Id> {
        match self.take_var(env, k)? {
            Value::Cont(c) => Ok(c),
            v => ill(format!("`{k}` is {}, not a continuation", self.show(&v))),
        }
    }

    /// Leaves a `with`: its `finally` (which sees the own capability as its `finally[c]` binder),
    /// then deactivation.
    fn exit_with(&mut self, inst: Id, v: Value<'p>) -> R<Mode<'p>> {
        let &InstKind::User { decl, .. } = &self.insts[inst].kind else {
            panic!("a user handler");
        };
        let Some(fb) = &decl.finally else {
            self.finish_with(inst)?;
            return Ok(Mode::Ret(v));
        };
        let mut fenv = self.handler_env(inst);
        if let Some(c) = &decl.finally_cap {
            fenv = bind(&fenv, c, Bind::Cap(inst));
        }
        step!(
            self,
            StepKind::Enter(Frame::Finally {
                inst,
                handler: &decl.name,
            })
        );
        self.k.push(K::Finally { inst, v });
        Ok(self.block(fb, fenv))
    }

    /// Leaves instance `i`'s `with`: its state's drop and its own region's release wait for a
    /// `free` the step owes (`Owed::Finish`, `Owed::State`).
    fn finish_with(&mut self, i: Id) -> R<()> {
        if self.owing.is_some() {
            self.owe(Owed::Finish(i));
            return Ok(());
        }
        self.uninstall(i);
        self.finish_state(i, 0)
    }

    /// Handler state dies with the handler: whatever `finally` left in instance `i`'s fields
    /// from `from` on is dropped here, at the `with`, then the region it owns is released.
    fn finish_state(&mut self, i: Id, from: usize) -> R<()> {
        let at = self.insts[i].with.map(Site::At);
        let n = self.insts[i].fields.len();
        for j in from..=n {
            if self.owing.is_some() {
                self.owe(Owed::State { inst: i, from: j });
                return Ok(());
            }
            if j == n {
                break;
            }
            if let Some(v) = self.insts[i].fields[j].1.take() {
                self.dropped(at, SelfField(self.insts[i].fields[j].0), v)?;
            }
        }
        if self.insts[i].owns_region {
            let r = self.inst_region(i)?;
            self.finish_release(r)?;
        }
        Ok(())
    }

    fn uninstall(&mut self, i: Id) {
        step!(
            self,
            StepKind::Uninstall {
                inst: i,
                handler: self.inst_name(i),
            }
        );
        if self.insts[i].active && self.executor(i) {
            self.executors -= 1;
        }
        self.insts[i].active = false;
    }

    /// Installs user handler `decl` at `targs` over capabilities `caps`, its state holding
    /// `vals`: the instance and its `with` frames, ready for the body. `installed`: the effect
    /// arguments a canonical installation wrote, resolved where it is written
    /// (`region-identity`).
    fn install(
        &mut self,
        decl: &'p HandlerDecl,
        targs: Vec<Ty>,
        caps: Vec<Id>,
        vals: Vec<Value<'p>>,
        installed: Option<Vec<Ty>>,
    ) -> R<Id> {
        let fields: Vec<(&'p str, Option<Value<'p>>)> = decl
            .fields
            .iter()
            .map(|p| p.name.as_str())
            .zip(vals.into_iter().map(Some))
            .collect();
        let region_from = match &decl.attrs.region_from {
            Some(p) => match decl.caps.iter().position(|c| c.name == *p) {
                Some(pos) => Some(self.inst_region(caps[pos])?),
                None => {
                    return ill(format!(
                        "`region {p}` names no capability of `{}`",
                        decl.name
                    ));
                }
            },
            None => None,
        };
        // A feature handler's installation asks the root's `Cpu` it is given and halts where the
        // CPU lacks the feature (W-Root clause 1, systems.md §18.4): a use of that capability,
        // which the `effect-row` monitor charges with the halt, as R-GroundCharge does.
        if let Some(f) = Feature::of_handler(decl) {
            let Some(&cpu) = caps.first() else {
                return ill(format!("`{}` is given no `Cpu`", decl.name));
            };
            self.row_inst(cpu, f.op())?;
            let halt = crate::syntax::Ground::of(&[crate::syntax::GroundAtom::Halt]);
            self.row_ground(halt, f.op())?;
            if !self.left.cpu.has(f) {
                return Err(Stop::Halt(f.lacked()));
            }
        }
        let role = self.idx.role(&decl.effect);
        let h_tenv = type_env(None, &decl.tparams, targs.clone());
        let eff_args: Vec<Ty> = (decl.effect_args.iter())
            .map(|(t, _)| subst_ty_env(t, &h_tenv).into_owned())
            .collect();
        let handles = eff_args.iter().any(|t| self.names_region(t));
        let eff_args = self.effect_args_of(&decl.effect, eff_args);
        // The clause environment, built once: every clause entry starts from it.
        let tenv = type_env(
            cap_env(&decl.caps, caps.iter().copied()),
            &decl.tparams,
            targs,
        );
        let u = identity::Entered {
            name: &decl.name,
            rparams: identity::region_params(&decl.tparams),
            cparams: &decl.caps,
            caps: &caps,
            params: &decl.fields,
            own_ambient: true,
            handler: true,
        };
        let h = self.header(
            std::ptr::from_ref(decl).addr(),
            &u,
            (decl.effect_args.iter()).map(|(t, _)| t),
        );
        let tenv = match handles || installed.is_some() || self.identity_needed(h, &u, &tenv) {
            true => {
                let vals: Vec<_> = fields.iter().map(|(_, v)| v.as_ref()).collect();
                let tys: Vec<&Ty> = match handles {
                    true => decl.effect_args.iter().map(|(t, _)| t).collect(),
                    false => Vec::new(),
                };
                let (mut scope, handled) = self.identity_enter(&u, &vals, &tenv, &tys)?;
                scope.handled = handled;
                scope.installed = installed;
                match scope.says(true) {
                    true => push(&tenv, Entry::Regions(Rc::new(scope))),
                    false => tenv,
                }
            }
            false => tenv,
        };
        let i = self.push_inst(|i| {
            let env = bind(&tenv, "self", Bind::SelfInst(i));
            let kind = InstKind::User { decl, env };
            Inst::new(kind, &decl.effect, role, eff_args, fields)
        });
        if self.executor(i) {
            self.executors += 1;
        }
        if decl.exclusive_state() {
            self.insts[i].thread = Some(self.thread);
        }
        if role.allocator() {
            match region_from {
                Some(r) => self.insts[i].region = Some(r),
                None => {
                    let region = self.new_region(None);
                    step!(
                        self,
                        StepKind::RegionNew {
                            region,
                            class: None,
                        }
                    );
                    self.insts[i].region = Some(region);
                    self.insts[i].owns_region = true;
                }
            }
        }
        step!(
            self,
            StepKind::Install {
                inst: i,
                handler: &decl.name,
                effect: &decl.effect,
            }
        );
        self.insts[i].with = self.point;
        self.k.push(K::WithOuter {
            inst: i,
            thread: self.thread,
        });
        self.k.push(K::WithBody {
            inst: i,
            task: false,
            frame: None,
            group: None,
        });
        Ok(i)
    }

    /// Installs the canonical handler of `effect<args>` (R-Canon): first, recursively, the
    /// canonical instances its trait capabilities name, so they end after it; its row
    /// capabilities are taken by instance from `row`, the installation's `c̄`.
    fn install_canon(
        &mut self,
        effect: &str,
        args: &[Ty],
        row: &[Id],
        depth: u32,
        installed: Option<Vec<Ty>>,
    ) -> R<Id> {
        if depth > self.left.depth {
            return Err(Stop::Limit(Limit::Depth));
        }
        let served = (row.iter())
            .find_map(|&i| self.insts[i].region)
            .map_or_else(|| AMBIENT.into(), identity::known);
        let Some(res) = self.idx.canon_resolve(effect, args, &served) else {
            let eff = crate::syntax::fmt_effect(effect, args);
            return ill(format!("no `canon {eff}` resolves"));
        };
        if !res.handler.fields.is_empty() {
            return ill(format!(
                "canonical handler `{}` has state fields",
                res.handler.name
            ));
        }
        let mut caps = Vec::with_capacity(res.handler.caps.len());
        for c in self.idx.canon_caps(res.handler, &res.targs) {
            caps.push(match c {
                // An `Alloc` supplies a `Free` it includes (design decision 52).
                CanonCap::Row(e, a) => {
                    let a = self.effect_args_of(&e, a);
                    let exact = |&&i: &&Id| self.insts[i].effect == e && self.insts[i].args == a;
                    match (row.iter().find(exact))
                        .or_else(|| row.iter().find(|&&i| self.inst_of(i, &e, &a)))
                    {
                        Some(&i) => i,
                        None => {
                            let eff = crate::syntax::fmt_effect(&e, &a);
                            return ill(format!(
                                "`canon {effect}` needs a `{eff}` capability, and none is given"
                            ));
                        }
                    }
                }
                CanonCap::Trait(e, a) => self.install_canon(&e, &a, row, depth + 1, None)?,
            });
        }
        let i = self.install(res.handler, res.targs, caps, Vec::new(), installed)?;
        self.insts[i].canon = true;
        Ok(i)
    }

    /// Runs `at`'s transfer once its operands are `vals`: `at` is then the running activation's
    /// point (`M::point`).
    fn then(&mut self, at: &'p Expr, then: Then<'p>, vals: Vals<'p>, env: Env<'p>) -> R<Mode<'p>> {
        self.point = Some(at);
        match then {
            Then::Fn(f, targs, caps, frame) => {
                // R-FrameAlloc clause 5: the callee's frame is a chunk of the `Alloc` this call
                // supplies for its first, taken before it is entered; the checker's mark names
                // that argument.
                match frame {
                    Some(j) if j < caps.len() => {
                        let a = caps[j];
                        let then = Framed::Fn {
                            f,
                            targs,
                            caps,
                            vals,
                        };
                        self.frame_take(a, "a recursive call's frame", then)
                    }
                    _ => self.call_fn(f, targs, caps, vals),
                }
            }
            Then::Closure(c, caps, inline, frame, boxed) => {
                if let Some(o) = boxed {
                    self.check_obj(o)?;
                }
                // R-FrameAlloc clause 12: a suspending `dyn` call's callee frame is a chunk of
                // the `Alloc` it supplies, taken at every such call the checker records. The
                // call's own mark is read first: most calls take no frame, and it spares them
                // the roles' lookups.
                let first_alloc =
                    || (c.caps.iter()).position(|p| self.idx.role(&p.effect) == Role::Alloc);
                match frame.and_then(|_| first_alloc()) {
                    Some(j) if j < caps.len() => {
                        let a = caps[j];
                        let then = Framed::Closure {
                            c,
                            caps,
                            vals,
                            inline,
                        };
                        self.frame_take(a, "a `dyn` call's frame", then)
                    }
                    _ => self.call_closure(&c, caps, vals, inline),
                }
            }
            Then::Extern(x) => {
                if self.comptime {
                    return Err(Stop::Foreign(x.name.clone()));
                }
                if x.as_static().is_some() {
                    return Ok(Mode::Ret(self.static_addr(x)?));
                }
                let (env, cells) = self.bind_params(None, &x.params, vals)?;
                self.row_extern(x)?;
                let Some(body) = &x.body else {
                    return ill(format!(
                        "`{}` has no model: a linked extern with authority runs only natively, called by its effect's `link` handler, which only the root installs (W-Link, W-Root)",
                        x.name
                    ));
                };
                Ok(self.enter_fn(&x.name, cells, Some(x.abi), body, env, false, None, None))
            }
            Then::Perform(i, op, e) => {
                self.cur_expr = Some(e);
                self.perform(i, op, vals.into_vec(), env)
            }
            Then::Lit(lit) => {
                let o = self.new_lit_obj(lit, vals.into_vec());
                self.identity_obj(o, || format!("a `{}` literal", self.ty(o)))?;
                Ok(Mode::Ret(Value::Obj(o)))
            }
            Then::Array => Ok(Mode::Ret(self.array_lit(at, vals.into_vec(), &env)?)),
            Then::New(lit, i) => {
                let region = self.inst_region(i)?;
                let layout = match &lit {
                    NewLit::Struct(s, targs, _) => {
                        self.ty_layout(&Ty::Named(s.name.as_str().into(), None, targs.clone()))
                    }
                    NewLit::Variant(e, _, targs) => {
                        self.ty_layout(&Ty::Named(e.name.as_str().into(), None, targs.clone()))
                    }
                    NewLit::Dyn(_, layout) => *layout,
                    NewLit::Value => self.value_layout(&vals[0]),
                };
                let at = Placing {
                    layout,
                    owner: matches!(self.insts[i].kind, InstKind::Region(_)),
                };
                self.k.push(K::Alloced {
                    lit: Box::new(lit),
                    vals: vals.into_vec(),
                    region,
                    env: env.clone(),
                    at,
                });
                let l = self.layout_value(at.layout)?;
                self.perform(i, "alloc", vec![l], env)
            }
            Then::With {
                decl,
                targs,
                cap,
                caps,
                body,
            } => {
                let i = self.install(decl, targs, caps.to_vec(), vals.into_vec(), None)?;
                Ok(self.block(body, bind(&env, cap, Bind::Cap(i))))
            }
            Then::Builtin {
                name,
                arity,
                targs,
                args,
                caps,
            } => {
                // The arguments moved the span; a panic site panics at the call.
                if arity == CapArity::Panic {
                    self.span = at.span;
                }
                if let Some(r) = arith::scalar_arith(name, &vals) {
                    self.via.set(alias::UNKNOWN);
                    return match r {
                        Ok(v) => Ok(Mode::Ret(v)),
                        Err(msg) => self.trigger_panic(&caps, msg, env),
                    };
                }
                self.builtin_done(name, arity, targs, args, at.span, caps, vals, env)
            }
            Then::Submit(args, op, held, loopback) => {
                let t = self.table_at(&args[0], &env)?;
                self.slot_submit(t, op, held, vals.into_vec(), loopback)
            }
            Then::Sys(op, e, SysCall::Run) => {
                self.cur_expr = Some(e);
                self.sys_wait(Blocked::new(e, op, vals.into_vec(), None))
            }
            Then::Sys(op, _, SysCall::Try) => self.sys_try(op, vals.into_vec()),
            Then::Sys(op, e, SysCall::In(table)) => {
                self.cur_expr = Some(e);
                let t = self.table_at(table, &env)?;
                self.sys_wait(Blocked::new(e, op, vals.into_vec(), Some(t)))
            }
        }
    }

    fn cap_arg(&mut self, env: &Env<'_>, c: &CapArg) -> R<Id> {
        match &c.kind {
            CapArgKind::Name(n) => self.cap(env, n),
            CapArgKind::Region(owner, which) => {
                let r = self.region_named(env, owner)?;
                let role = match which {
                    RegionCap::Alloc => Role::Alloc,
                    RegionCap::Free => Role::Free,
                };
                let mut inst = Inst::new(
                    InstKind::Region(r),
                    role.effect(),
                    role,
                    Vec::new(),
                    Vec::new(),
                );
                inst.region = Some(r);
                // R-Owner: `with r { … }` supplies `r.alloc` lexically, as the checker's active set.
                inst.active = *which == RegionCap::Free || activated(env, r);
                Ok(self.push_inst(|_| inst))
            }
        }
    }

    fn cap_args(&mut self, env: &Env<'_>, caps: &[CapArg]) -> R<Ids> {
        // Most calls pass none, one (a panic site's `Panic`) or two: held inline, no list.
        let mut ids = Ids::with_capacity(caps.len());
        for c in caps {
            ids.push(self.cap_arg(env, c)?);
        }
        Ok(ids)
    }

    fn trigger_panic(&mut self, caps: &[Id], msg: &str, env: Env<'p>) -> R<Mode<'p>> {
        let Some(&p) = caps.first() else {
            return viol(
                Monitor::Ambient,
                format!("panic `{msg}` with no `Panic` capability supplied"),
            );
        };
        if self.insts[p].effect != RootEffect::Panic.name() {
            return ill("capability supplied to panic site is not `Panic`");
        }
        self.perform(p, "panic", vec![Value::Str(msg.into())], env)
    }

    /// A bounds check that failed on index `i` of `len` elements: `panic("index out of
    /// bounds")` through `[p]`, or, when `p` is the root's, a halt whose message names both, in
    /// Rust's words (decision 4442); native code formats the same (`weir_rt_fatal_bounds`).
    fn trigger_bounds(&mut self, caps: &[Id], i: i128, len: i128, env: Env<'p>) -> R<Mode<'p>> {
        let root = (caps.first()).is_some_and(|&p| matches!(self.insts[p].kind, InstKind::Root(_)));
        if root {
            let msg = format!("{OOB}: the len is {len} but the index is {i}");
            return self.trigger_panic(caps, &msg, env);
        }
        self.trigger_panic(caps, OOB, env)
    }

    fn perform(
        &mut self,
        i: Id,
        op: &'p str,
        mut args: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        self.perform_begin(i, op)?;
        let msg = |args: &[Value<'p>]| match args.first() {
            Some(Value::Str(s)) => s.to_string(),
            _ => String::new(),
        };
        match &self.insts[i].kind {
            InstKind::Root(r) => match r.effect {
                RootEffect::Panic | RootEffect::Fatal => {
                    let m = msg(&args);
                    self.trace_entry(format!("fatal:{m}"));
                    Err(Stop::Fatal(Box::new((m, self.trap_site()))))
                }
                RootEffect::Process => Err(Stop::Halt("abort".into())),
                RootEffect::Throw | RootEffect::Exit => self.abort(Unwind {
                    target: i,
                    payload: Payload::Raise(op, args),
                    sites: Sites::at(self.point),
                }),
                RootEffect::Signal => {
                    self.trace_entry(format!("signal:{}", msg(&args)));
                    Ok(Mode::Ret(Value::Unit))
                }
                RootEffect::Stderr => {
                    let text = match op {
                        "write_bytes" | "try_write" => self.bytes_text(args)?,
                        _ => msg(&args),
                    };
                    // One entry per write, its line's own `\n` left to the trace's separator
                    // (decision 4212): a program writes whole lines, as on a real stderr. A
                    // `try_write` of nothing (`StderrWrite`'s flush) is no entry.
                    if !(op == "try_write" && text.is_empty()) {
                        let line = text.strip_suffix('\n').unwrap_or(&text);
                        self.trace_entry(format!("stderr:{line}"));
                    }
                    Ok(Mode::Ret(self.unit_or_ok(op)))
                }
                RootEffect::Stdout => Ok(Mode::Ret(self.stdout_op(op, args)?)),
                RootEffect::Alloc | RootEffect::Free => {
                    let region = self.inst_region(i)?;
                    Ok(Mode::Ret(self.root_storage_op(region, op, &args)?))
                }
                RootEffect::Threads => Ok(Mode::Ret(self.threads_op(op, &args)?)),
                RootEffect::Reactor | RootEffect::Sys | RootEffect::Loopback => {
                    ill(format!("`{}` has no op `{op}`", r.effect.name()))
                }
                RootEffect::Lock => self.lock_op(op, args, env),
                RootEffect::Env => Ok(Mode::Ret(self.env_op(op, &args)?)),
                RootEffect::Stdin => Ok(Mode::Ret(self.stdin_op(op, &args)?)),
                // The run's streams are captured, so none is a terminal (W-Root clause 5).
                RootEffect::Terminal => match op {
                    "stdin" | "stdout" | "stderr" => Ok(Mode::Ret(Value::Bool(false))),
                    _ => ill(format!("`Terminal` has no op `{op}`")),
                },
                RootEffect::Cpu => match Feature::of_op(op) {
                    Some(f) => Ok(Mode::Ret(Value::Bool(self.left.cpu.has(f)))),
                    None => ill(format!("`Cpu` has no op `{op}`")),
                },
            },
            InstKind::Region(r) => {
                let r = *r;
                if self.regions[r].released() {
                    return viol(
                        Monitor::RegionLiveness,
                        "an allocation through a released region",
                    );
                }
                // An arena bumps in chunks its backing gives it, a pool takes a node from it per
                // block (`owner_alloc`); neither frees one by one, and both leave a block a clause
                // asks them to resize as it is.
                match op {
                    "alloc" => {
                        let l = self.layout_of_value(&args[0])?;
                        self.owner_alloc(r, l, Got::Value)
                    }
                    _ => Ok(Mode::Ret(Value::Unit)),
                }
            }
            // `Isa.level`, which the prelude's handlers answer with no clause: the run's one
            // level (systems.md §18.4 "A kernel chosen by level").
            &InstKind::User { decl, .. } if crate::prelude::answers_isa_level(decl, op) => {
                let level = crate::prelude::IsaLevel::interpreted(self.left.cpu);
                let Some((e, v)) = self.idx.variant(level.variant()) else {
                    return ill(format!("no prelude `{}`", level.variant()));
                };
                Ok(Mode::Ret(Value::Obj(self.variant_obj(
                    e,
                    v,
                    Vec::new(),
                    Vec::new(),
                ))))
            }
            &InstKind::User { decl, .. } => {
                let Some(cl) = decl.clauses.iter().find(|c| c.op == op) else {
                    return ill(format!("handler `{}` has no clause `{op}`", decl.name));
                };
                for (k, a) in args.iter().enumerate() {
                    self.identity_op(i, op, Some(k), a)?;
                }
                self.envelope_op_args(&decl.effect, op, &mut args);
                // R-ShareCap: an exclusive-receiver token is affine.
                if let Some(t) = self.insts[i].thread
                    && t != self.thread
                {
                    return viol(
                        Monitor::Migration,
                        format!(
                            "exclusive handler `{}` created on thread {t} is used on thread {}",
                            decl.name, self.thread
                        ),
                    );
                }
                match cl.kind {
                    Kind::Tail | Kind::Fallible => self.call_clause(i, cl, args, None, None),
                    Kind::Raise => self.abort(Unwind {
                        target: i,
                        payload: Payload::Raise(op, args),
                        sites: Sites::at(self.point),
                    }),
                    Kind::Terminal => {
                        self.k.push(K::Terminal { op });
                        self.call_clause(i, cl, args, None, None)
                    }
                    Kind::Linear | Kind::Once => self.suspend(i, decl, cl, args),
                }
            }
        }
    }

    /// What a perform of `op` on instance `i` does before its handler runs: the count, the
    /// step, the ambient check and the `effect-row` charge.
    pub(super) fn perform_begin(&mut self, i: Id, op: &'p str) -> R<()> {
        self.effects += 1;
        step!(
            self,
            StepKind::Perform {
                inst: i,
                handler: self.inst_name(i),
                effect: self.insts[i].effect,
                op,
                kind: self.op_kind(i, op),
            }
        );
        if !self.insts[i].active {
            return viol(
                Monitor::Ambient,
                format!(
                    "`{op}` performed on an inactive `{}` handler",
                    self.insts[i].effect
                ),
            );
        }
        self.row_op(i, op)
    }

    /// Where a root panic is reported (decision 4441): the innermost point of the user's own
    /// code, as Rust reports a slice index that fails inside `core`. A point in std or the
    /// prelude gives way to its activation's entry: a call's site, or, for a clause, the `with`
    /// that installed its handler (passing over the performer's frames down to that `with`'s
    /// delimiter). Native code gets the same point by passing it down as the root `Panic`
    /// capability's pointer (`LowerFn::site_cap`).
    fn trap_site(&self) -> Span {
        let prog = self.idx.program();
        let mut at = self.point.map_or(self.span, |e| e.span);
        let mut to_with = None;
        for f in self.k.iter().rev() {
            if !prog.library_at(at) {
                break;
            }
            match (f, to_with) {
                (K::WithBody { inst, .. }, Some(w)) if *inst == w => to_with = None,
                (_, Some(_)) => {}
                (K::Call { site: Some(e), .. } | K::DropBody { site: Some(e), .. }, None) => {
                    at = e.span
                }
                (K::Clause { inst, .. }, None) => {
                    if let Some(w) = self.insts[*inst].with {
                        at = w.span;
                        to_with = Some(*inst);
                    }
                }
                _ => {}
            }
        }
        at
    }

    /// A `held` closure argument captures its copy values by value where the argument's value
    /// is taken, after its blocks end and before the perform's later arguments run: the task it
    /// becomes may run after the frames that hold them have ended (R-Held clause 4). `k` is the
    /// argument's index among the operands of `then`.
    fn hold_arg(&mut self, then: &Then<'p>, k: usize, a: &mut Value<'p>) -> R<()> {
        let (Value::Closure(c), &Then::Perform(i, op, _)) = (&*a, then) else {
            return Ok(());
        };
        let InstKind::User { decl, .. } = &self.insts[i].kind else {
            return Ok(());
        };
        let held = (self.idx.op(&decl.effect, op)).and_then(|d| d.params.get(k));
        if !held.is_some_and(|p| p.held) {
            return Ok(());
        }
        let c = Shared::clone(c);
        let mut env = c.env.clone();
        // The start guards run in the task too (R-Held clause 9); a moved capture is the task's
        // own cell already.
        let mut names = self.prep.free(c.params, c.body).to_vec();
        for (_, m) in c.held.iter().flat_map(|h| h.cells.iter()) {
            if let Some(Guard::Block(g)) = &m.guard {
                names.extend(self.prep.free(&[], g).iter());
            }
        }
        for n in names {
            if (c.held.iter().flat_map(|h| h.cells.iter())).any(|(_, m)| m.name == n) {
                continue;
            }
            if let Some(Bind::Cell(cell)) = lookup(&c.env, n)
                && let Some(v) = self.cells[cell].val.clone()
                && self.copyable(&v)
            {
                let v = self.copy(&v)?;
                let fresh = self.new_cell(n, v);
                env = bind(&env, n, Bind::Cell(fresh));
            }
        }
        *a = Value::Closure(Shared::new(Closure {
            env,
            ..Closure::clone(&c)
        }));
        Ok(())
    }

    /// A suspending op: the capture of the continuation.
    fn suspend(
        &mut self,
        i: Id,
        decl: &'p HandlerDecl,
        cl: &'p Clause,
        args: Vec<Value<'p>>,
    ) -> R<Mode<'p>> {
        // The clause is entered here; a held loan must fire before the capture fails.
        self.check_loan(i, &cl.op)?;
        let delimiter = self
            .k
            .iter()
            .rposition(|f| matches!(f, K::WithBody { inst, .. } if *inst == i));
        let Some(pos) = delimiter else {
            return viol(
                Monitor::Ambient,
                format!("`{}` suspends outside the body of its handler", cl.op),
            );
        };
        // The capture is edge `S` of each bounded extent it takes frames of (`row.rs`).
        self.row_edge(i, crate::bound::EdgeKind::S, || format!("`{}`", cl.op))?;
        let frames = self.k.split_off(pos);
        self.pay(frames.len() as u64)?;
        // R-FFI-Unwind: a foreign frame cannot be captured into a continuation, under any ABI.
        if let Some(name) = frames.iter().find_map(|f| match f {
            K::Call {
                name,
                foreign: Some(_),
                ..
            } => Some(*name),
            _ => None,
        }) {
            return viol(
                Monitor::ForeignUnwind,
                format!(
                    "suspension `{}` crossed the frame of extern `{name}`",
                    cl.op
                ),
            );
        }
        // A thread is not a task: a `par` branch suspends only inside it (R-Par).
        if frames
            .iter()
            .any(|f| matches!(f, K::ParBranch { .. } | K::ParJoin { .. }))
        {
            return viol(
                Monitor::Ambient,
                format!("`{}` suspends out of a `par` branch", cl.op),
            );
        }
        // An allocator clause the interpreter runs for its own storage returns to it (`nest.rs`).
        if frames.iter().any(|f| matches!(f, K::Nested(_))) {
            return ill(format!(
                "`{}` suspends out of an allocator clause a region owner or a frame runs",
                cl.op
            ));
        }
        let shielded = frames.iter().any(|f| matches!(f, K::Shield));
        let n = frames.len();
        let (clock, strand) = self.hb.capture();
        let c = self.conts.push(Cont {
            state: ContState::Fresh(frames),
            inst: i,
            clock,
            strand,
            taken: None,
            once: cl.kind == Kind::Once,
            site: self.point,
            label: 0,
            joined: false,
            moves: false,
            thread: self.thread,
            home: self.thread,
        });
        step!(
            self,
            StepKind::Capture {
                cont: c,
                inst: i,
                frames: n,
            }
        );
        // The clause runs where its `with` (or the clause run below it that resumed the body)
        // runs: a perform from a continuation that a `strict` resume moved hands it back there.
        if let Some(K::WithOuter { thread, .. } | K::ResumeRet { thread, .. }) = self.k.last() {
            let t = *thread;
            self.set_thread(t);
        }
        let home = self.thread;
        self.conts[c].home = home;
        let s = Suspension {
            i,
            decl,
            cl,
            args,
            cont: c,
            shielded,
        };
        // Run by a clause's non-tail drive, its frame is a chunk (R-FrameAlloc clauses 6, 8).
        let clause_cap = self.nested_clause_cap(i);
        self.suspended(s, clause_cap)
    }

    /// Suspension `s`'s clause runs once its continuation is captured, its frame a chunk of
    /// `clause_cap` when there is one; a prelude executor may cancel a `once` suspension no
    /// `shield` covers instead.
    fn suspended(&mut self, s: Suspension<'p>, clause_cap: Option<Id>) -> R<Mode<'p>> {
        if s.cl.kind == Kind::Once
            && !s.shielded
            && prelude::cancelling_executor(s.decl)
            && self.choose(Choice::ExecutorCancel)
        {
            self.k.push(K::CancelHalt);
            return self.resume_cont(s.cont, None);
        }
        match clause_cap {
            Some(a) => self.frame_take(a, "a nested clause's frame", Framed::Clause(s)),
            None => {
                let m = self.call_clause(s.i, s.cl, s.args, Some(s.cont), None)?;
                self.yield_point(m)
            }
        }
    }
}
