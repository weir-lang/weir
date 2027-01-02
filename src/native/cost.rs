//! `weir build --cost-report`: what each function instance of the lowered program costs, read
//! from what lowering decided and nothing estimated (docs/commands.md "weir build"). Lowering
//! records a note at each allocation, bounds check and suspension it emits (`Note`, kept only
//! when the report is asked for) and describes each unit it made (`Unit`); the frames, their
//! start sites, the runtime calls and the block moves are read off the final MIR, the one
//! `llvm.rs` emits.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;

use super::mir::{
    Callee, InstanceCount, IrFn, MirFn, MirProgram, MirTy, Operand, Pass, RtFn, Rvalue, Stmt,
    Terminator,
};
use crate::json::Json;
use crate::syntax::{SourceMap, Span};

/// The least size, in bytes, of a block move the report lists: a copy above it is worth a look
/// on a hot path, one at or below it is a few register moves.
pub const COPY_THRESHOLD: usize = 64;

/// What lowering noted at one place of a unit.
#[derive(Clone, Debug)]
pub enum Note {
    /// An `Alloc` op the unit performs: `op` is `alloc`, `free` or `resize` (or `slots table`,
    /// a table's state taken at `slots[c]()`), `by` the allocator it resolves to.
    Alloc {
        op: &'static str,
        by: String,
        at: Span,
    },
    /// An index or slice bound: tested at run time (`retained`), or proved and not tested.
    Bounds { retained: bool, at: Span },
    /// The unit's own suspension.
    Suspends { what: String, at: Span },
    /// A suspending perform of `op` (`E.op`), whose clause its handler's drive runs: the
    /// clause's instance, which the report follows as a call, or `None` where lowering made
    /// none.
    Perform { op: String, clause: Option<String> },
}

/// A unit lowering made: the item it instantiates as the program names it, the item's Core W
/// name as `MirProgram::instances` counts it (`None` for a unit it does not count), what kind
/// of unit it is, the instance's specialisation (type arguments, capabilities, closure
/// literals) and where the item is declared.
#[derive(Clone, Debug)]
pub struct Unit {
    pub item: String,
    pub counted: Option<String>,
    pub kind: String,
    pub spec: String,
    pub at: Option<Span>,
}

/// What lowering hands the report: its notes and its units, by symbol.
#[derive(Clone, Debug, Default)]
pub struct Lowered {
    pub notes: HashMap<String, Vec<Note>>,
    pub units: HashMap<String, Unit>,
}

/// A source line.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Site {
    pub file: String,
    pub line: u32,
}

impl std::fmt::Display for Site {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}", self.file, self.line)
    }
}

/// Why a suspending instance suspends: its own first suspension, or the first call of a
/// suspending instance it makes, followed (`via`, the instances on the way) to that one's.
#[derive(Clone, Debug)]
pub struct Why {
    pub what: String,
    pub at: Option<Site>,
    pub via: Vec<String>,
}

/// One place an instance's frame is started, and where that frame's bytes are.
#[derive(Clone, Debug)]
pub struct Start {
    pub by: String,
    pub at: Option<Site>,
    pub backing: String,
    /// Whether each call takes a frame of its own (`Some(true)`), or the frame sits in storage
    /// the caller reuses (`Some(false)`); `None` where that is chosen at run time.
    pub per_call: Option<bool>,
    /// How many starts at that line by that caller share this.
    pub count: usize,
}

#[derive(Clone, Debug)]
pub struct Frame {
    pub size: usize,
    pub align: usize,
    pub starts: Vec<Start>,
}

/// One allocation site: what it asks for (an `Alloc` op, a frame and the blocks it takes, a
/// runtime entry point by its C symbol), at which line, through which allocator, how often.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct AllocSite {
    pub at: Option<Site>,
    pub op: String,
    pub by: String,
    pub count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Copy {
    pub at: Option<Site>,
    /// Its size, or `None` for a length known at run time.
    pub bytes: Option<usize>,
    pub how: &'static str,
}

/// The allocation sites of the instances one reaches through its calls, starts, the closures
/// it makes, the clauses its suspending performs run and the glue it hands the runtime,
/// transitively (`callees`): how many, in how many instances.
#[derive(Clone, Copy, Debug, Default)]
pub struct Reached {
    pub sites: usize,
    pub through: usize,
}

/// Whether an instance allocates: `No` when neither it nor any instance it reaches has an
/// allocation site and nothing on the way went unfollowed; `Yes` when one of them has a site;
/// `Unknown` with the first thing the walk could not follow, met breadth first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Allocates {
    No,
    Yes,
    Unknown(String),
}

/// What a call the walk does not follow is.
#[derive(Clone, Debug)]
enum Unfollowed {
    /// A call through a closure value, which names no instance.
    Closure,
    /// A linked extern's C function, by its symbol.
    Extern(String),
    /// The C function at an address (`link *p`).
    Pointer,
    /// A direct call of a symbol that names no instance and no extern.
    Unnamed(String),
    /// A suspending perform of `E.op` whose clause lowering made no instance of.
    Perform(String),
}

impl Unfollowed {
    fn text(&self, unit: &str) -> String {
        match self {
            Unfollowed::Closure => format!("a call through a closure value in `{unit}`"),
            Unfollowed::Extern(sym) => format!("extern `{sym}`, called in `{unit}`"),
            Unfollowed::Pointer => format!("a call of the C function at an address in `{unit}`"),
            Unfollowed::Unnamed(sym) => {
                format!("a call of `{sym}`, which names no instance, in `{unit}`")
            }
            Unfollowed::Perform(op) => format!("suspending perform of `{op}` in `{unit}`"),
        }
    }
}

/// What a unit calls: the instances, in the order met, and what it calls that names none.
#[derive(Clone, Debug, Default)]
struct Edges {
    to: Vec<usize>,
    unfollowed: Vec<Unfollowed>,
}

/// What a runtime entry point does with memory, from what rt.c and rt_dev.c call (`rt_mem`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtMem {
    /// Takes and gives back no block, or only the harness's (the `WEIR_RT=--report` trace, a
    /// halting message).
    Nothing,
    /// A step of an `Alloc` op lowering notes at its source line (`Note::Alloc`).
    Noted,
    /// A frame, listed with its size and the blocks it asks for where it is taken.
    Frame,
    /// Takes or gives back a block through the backing pair its first two arguments are.
    Backing,
    /// Takes or gives back blocks through the backing of the owner its first argument points
    /// to, named so.
    Owner(&'static str),
    /// Grows a table of the runtime's own from the root heap (`malloc`, `realloc`).
    Runtime,
}

const ARENA: &str = "its arena's backing";
const POOL: &str = "its pool's backing";
const SLOTS: &str = "its slots table's backing";

/// What runtime entry point `f` does with memory: one row per `rt_fns!` row, a new row
/// classified here as rt.c defines it.
pub fn rt_mem(f: RtFn) -> RtMem {
    use RtMem::*;
    match f {
        RtFn::Confine
        | RtFn::Halt
        | RtFn::Fatal
        | RtFn::FatalBounds
        | RtFn::FatalDetail
        | RtFn::Unwind
        | RtFn::Exit
        | RtFn::EnvArg
        | RtFn::EnvVar
        | RtFn::EnvVarAt
        | RtFn::EnvProgram
        | RtFn::StdinRead
        | RtFn::IsTerminal
        | RtFn::TerminalSize
        | RtFn::Thread
        | RtFn::StackSize
        | RtFn::ThreadsRefused
        | RtFn::CpuQuota
        | RtFn::OutUnit
        | RtFn::OutInt
        | RtFn::OutUint
        | RtFn::OutFloat
        | RtFn::OutBool
        | RtFn::OutChar
        | RtFn::OutStr
        | RtFn::OutTag
        | RtFn::OutArray
        | RtFn::ArenaInit
        | RtFn::PoolInit
        | RtFn::PoolFree
        | RtFn::PoolEnv
        | RtFn::Event
        | RtFn::Signal
        | RtFn::Stderr
        | RtFn::StderrBytes
        | RtFn::EventBytes
        | RtFn::Stdout
        | RtFn::StreamTry
        | RtFn::PoolMoved
        | RtFn::Coin
        | RtFn::Choice
        | RtFn::MapBytes
        | RtFn::TrackedRegister
        | RtFn::TrackedTake
        | RtFn::TrackedNext
        | RtFn::PoolRegister
        | RtFn::PoolTake
        | RtFn::PoolNext
        | RtFn::RcInit
        | RtFn::RcRegister
        | RtFn::RcInc
        | RtFn::RcDec
        | RtFn::ArcInc
        | RtFn::ArcDec
        | RtFn::Deadlock
        | RtFn::SlotTakeParked
        | RtFn::SlotDone
        | RtFn::SlotParked
        | RtFn::SlotLabel
        | RtFn::SlotKilled
        | RtFn::GroupEnter
        | RtFn::GroupLeave
        | RtFn::SlotGroupClose
        | RtFn::SlotGroupCancelled
        | RtFn::SlotJoinedParked
        | RtFn::SlotTakeJoinedParked
        | RtFn::SlotMark
        | RtFn::SlotShield
        | RtFn::SlotCancelled
        | RtFn::ShieldDepth
        | RtFn::SlotDrive
        | RtFn::SlotInflight
        | RtFn::SlotEnabled
        | RtFn::SlotBytesAt
        | RtFn::SlotLabelAt
        | RtFn::SlotTimed
        | RtFn::SlotUntilAt
        | RtFn::SlotCompletion
        | RtFn::SlotHand
        | RtFn::SlotCompletionBool
        | RtFn::SlotHandBool
        | RtFn::ParEscape
        | RtFn::LockAcquire
        | RtFn::LockRelease
        | RtFn::HandleClaim
        | RtFn::HandleRelease
        | RtFn::HandleEnd => Nothing,
        RtFn::HeapAlloc
        | RtFn::HeapRealloc
        | RtFn::HeapFree
        | RtFn::ArenaRefill
        | RtFn::ArenaRefillAligned
        | RtFn::ArenaAllocAligned
        | RtFn::ArenaResize
        | RtFn::PoolAlloc
        | RtFn::PoolBox
        | RtFn::SlotsInit => Noted,
        RtFn::FrameAlloc | RtFn::FrameChunk | RtFn::FrameChunkOver => Frame,
        RtFn::FrameChunkFree => Backing,
        RtFn::ArenaBacking | RtFn::ArenaDestroy | RtFn::TrackedDestroy => Owner(ARENA),
        RtFn::PoolBacking | RtFn::PoolNodeFree | RtFn::PoolDestroy | RtFn::PoolRelease => {
            Owner(POOL)
        }
        RtFn::SlotNew | RtFn::SlotGroup | RtFn::SlotDrop => Owner(SLOTS),
        RtFn::Init
        | RtFn::InitSealed
        | RtFn::RootBacking
        | RtFn::FrameFree
        | RtFn::DiskUnsynced
        | RtFn::DiskSettle
        | RtFn::DiskLose
        | RtFn::Comm
        | RtFn::Par
        | RtFn::SlotPark
        | RtFn::SlotParkGroup
        | RtFn::SlotWake
        | RtFn::SlotPushReady
        | RtFn::SlotNext
        | RtFn::SlotTake
        | RtFn::SlotSubmit
        | RtFn::SlotReap
        | RtFn::SlotCancel
        | RtFn::SlotCancelAll
        | RtFn::SlotKill
        | RtFn::SlotGroupJoin
        | RtFn::SlotGroupCancel
        | RtFn::SlotReapAt
        | RtFn::SlotFailAt
        | RtFn::SlotEndAt
        | RtFn::SlotShortAt
        | RtFn::Resolves
        | RtFn::SysRun
        | RtFn::SysTry
        | RtFn::SysRunIn
        | RtFn::HandleNew => Runtime,
    }
}

/// The runtime frame pool's largest class (rt.c `FRAME_MAX`): a larger frame is a block of the
/// root heap of its own size.
const FRAME_MAX: usize = 16384;

/// The size of the frame pool's class a frame of `size` bytes takes (rt.c `frame_class_size`
/// of `frame_class`): 16-byte steps up to 512 bytes, then eight steps per power of two.
fn frame_class_size(size: usize) -> usize {
    if size <= 512 {
        return size.max(32).next_multiple_of(16);
    }
    let step = 1 << ((size - 1).ilog2() - 3);
    ((size - 1) / step + 1) * step
}

/// What a frame of `size` bytes aligned to `align` asks a backing pair for: one chunk
/// (`layout::FRAME_CHUNK`), or, larger or aligned past it, whole chunks in one request.
fn chunks_asked(size: usize, align: usize) -> String {
    let (cs, ca) = crate::layout::FRAME_CHUNK;
    if size <= cs && align <= ca {
        format!("1 chunk of {cs}")
    } else {
        format!(
            "{} of {cs} in one request",
            count(size.div_ceil(cs), "chunk")
        )
    }
}

/// What a frame of `size` bytes asks the runtime's frame pool for, and where it comes from.
fn pool_asked(size: usize) -> (String, &'static str) {
    if size <= FRAME_MAX {
        let class = frame_class_size(size);
        (format!("a {class}-byte block"), "the runtime's frame pool")
    } else {
        (format!("a {size}-byte block"), "the root heap")
    }
}

/// One function instance's costs.
#[derive(Clone, Debug)]
pub struct FnCost {
    /// The name every line of it starts with: the item, `#k` after it when it has several
    /// instances, or a closure's, `with` body's or helper's kind at its first line.
    pub name: String,
    /// Its symbol in the IR (`%s.sframe.<symbol>` is its frame's type).
    pub symbol: String,
    pub item: String,
    pub unit: String,
    pub spec: String,
    pub at: Option<Site>,
    /// The item's instances, all and under its most shared type arguments (`--instances`).
    pub instances: Option<(usize, usize)>,
    /// `plain`, `in-place clause`, `drive clause` or `suspending`.
    pub kind: &'static str,
    pub why: Option<Why>,
    pub frame: Option<Frame>,
    pub allocates: Allocates,
    pub allocs: Vec<AllocSite>,
    pub reached: Reached,
    /// Lines with a bound tested at run time, each with how many distinct sites it holds.
    pub retained: Vec<(Option<Site>, usize)>,
    pub proved: usize,
    pub copies: Vec<Copy>,
}

#[derive(Clone, Debug, Default)]
pub struct Totals {
    pub instances: usize,
    pub frames: usize,
    pub alloc_sites: usize,
    pub retained: usize,
    pub proved: usize,
    pub copies: usize,
}

/// The report: the entry file, the copy threshold, every instance sorted by where it is
/// declared, then by name, and the totals.
#[derive(Clone, Debug)]
pub struct Report {
    pub file: String,
    pub threshold: usize,
    pub fns: Vec<FnCost>,
    pub totals: Totals,
}

/// The line `span` starts on.
fn site(sources: &SourceMap, span: Span) -> Option<Site> {
    let (file, loc, _) = sources.range(span);
    (loc.line != 0).then(|| Site {
        file: sources.name(file).to_string(),
        line: loc.line,
    })
}

/// Each statement of `f` with the source position it runs at (`Stmt::Loc`): a block's
/// statements before its first `Loc` are at the function's first position.
fn located(f: &MirFn) -> impl Iterator<Item = (Option<Span>, &Stmt)> {
    let first = (f.blocks.iter().flat_map(|b| &b.stmts)).find_map(|s| match s {
        Stmt::Loc(span) => Some(*span),
        _ => None,
    });
    f.blocks.iter().flat_map(move |b| {
        let mut at = first;
        b.stmts.iter().map(move |s| {
            if let Stmt::Loc(span) = s {
                at = Some(*span);
            }
            (at, s)
        })
    })
}

/// Each block's terminator with the position its block records last.
fn located_terms(f: &MirFn) -> impl Iterator<Item = (Option<Span>, &Terminator)> {
    let first = (f.blocks.iter().flat_map(|b| &b.stmts)).find_map(|s| match s {
        Stmt::Loc(span) => Some(*span),
        _ => None,
    });
    f.blocks.iter().map(move |b| {
        let at = (b.stmts.iter().rev()).find_map(|s| match s {
            Stmt::Loc(span) => Some(*span),
            _ => None,
        });
        (at.or(first), &b.term)
    })
}

/// Builds the report of `prog`, whose entry file is `file`, from what its lowering noted, for a
/// target with the CPU features `target` (`Isa::cpu_features`).
pub fn report(
    prog: &MirProgram,
    lowered: &Lowered,
    (sources, target): (&SourceMap, u8),
    file: &str,
) -> Report {
    let layouts = &prog.layouts;
    // As `llvm.rs` decides: while an instance has a CPU feature the target lacks, every value
    // holding a vector crosses a call in memory (`abi_pass`).
    let vec_mem = (prog.fns.iter()).any(|f| f.features & !target != 0);
    let index: HashMap<&str, usize> = (prog.fns.iter().enumerate())
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let counts: HashMap<&str, &InstanceCount> = (prog.instances.iter())
        .map(|c| (c.item.as_str(), c))
        .collect();
    let empty = Vec::new();

    // Each instance's unit, its own place, and its name before `#k`.
    let units: Vec<Unit> = (prog.fns.iter())
        .map(|f| match lowered.units.get(&f.name) {
            Some(u) => u.clone(),
            None => helper_unit(f),
        })
        .collect();
    let own_place = |f: &MirFn, u: &Unit| {
        (u.at.or_else(|| located(f).find_map(|(at, _)| at))).and_then(|s| site(sources, s))
    };
    // A task's step function records no line: it is at the function it runs, the first it
    // calls or starts (`tasks.rs`).
    let places: Vec<Option<Site>> = (prog.fns.iter().zip(&units))
        .map(|(f, u)| {
            let runs = (u.kind == "task").then(|| {
                let first = (f.blocks.iter().flat_map(|b| &b.stmts)).find_map(|s| match s {
                    Stmt::Call {
                        callee: Callee::Fn(c),
                        ..
                    }
                    | Stmt::StepStart { func: c, .. } => index.get(c.as_str()).copied(),
                    _ => None,
                });
                first.and_then(|j| own_place(&prog.fns[j], &units[j]))
            });
            runs.flatten().or_else(|| own_place(f, u))
        })
        .collect();
    let bases: Vec<String> = (units.iter().zip(&places))
        .map(|(u, at)| match (u.item.is_empty(), at) {
            (false, _) => u.item.clone(),
            (true, Some(at)) => format!("{}@{at}", u.kind.replace(' ', "-")),
            (true, None) => u.kind.replace(' ', "-"),
        })
        .collect();
    // The program's own files first, then std's and the prelude's (`<std>/…`), then units with
    // no line; an item with several instances numbers them by their specialisations.
    let rank = |at: &Option<Site>| match at {
        Some(s) if s.file.starts_with('<') => 1,
        Some(_) => 0,
        None => 2,
    };
    let mut order: Vec<usize> = (0..prog.fns.len()).collect();
    order.sort_by(|&a, &b| {
        let key = |i: usize| {
            let at = &places[i];
            (rank(at), at, &bases[i], &units[i].spec, &prog.fns[i].name)
        };
        key(a).cmp(&key(b))
    });
    let mut seen: HashMap<&str, usize> = HashMap::new();
    let mut per_base: HashMap<&str, usize> = HashMap::new();
    for &i in &order {
        *per_base.entry(&bases[i]).or_default() += 1;
    }
    let mut names = vec![String::new(); prog.fns.len()];
    for &i in &order {
        let base = bases[i].as_str();
        names[i] = if per_base[base] > 1 {
            let k = seen.entry(base).or_default();
            *k += 1;
            format!("{base}#{k}")
        } else {
            base.to_string()
        };
    }

    let notes_of = |i: usize| lowered.notes.get(&prog.fns[i].name).unwrap_or(&empty);
    let own_suspension = |i: usize| {
        notes_of(i).iter().find_map(|n| match n {
            Note::Suspends { what, at } => Some((what.clone(), *at)),
            _ => None,
        })
    };
    // The first call of a suspending instance each makes: a start its suspension passes on.
    let linked_callee = |i: usize| {
        located(&prog.fns[i]).find_map(|(_, s)| match s {
            Stmt::StepStart {
                func, linked: true, ..
            } => index.get(func.as_str()).copied(),
            _ => None,
        })
    };

    // Every start of each step function, with its caller and where its frame's bytes are.
    let mut starts: Vec<Vec<Start>> = vec![Vec::new(); prog.fns.len()];
    for (ci, f) in prog.fns.iter().enumerate() {
        let defs = definitions(f);
        for (at, s) in located(f) {
            let Stmt::StepStart { func, frame, .. } = s else {
                continue;
            };
            let Some(&j) = index.get(func.as_str()) else {
                continue;
            };
            let Some(st) = &prog.fns[j].step else {
                continue;
            };
            let layout = layouts.type_layout(MirTy::Struct(st.frame));
            let (backing, per_call) =
                frame_backing(prog, f, (&defs, layout), frame, &units, &index);
            let at = at.and_then(|s| site(sources, s));
            let same = |s: &&mut Start| s.by == names[ci] && s.at == at && s.backing == backing;
            match starts[j].iter_mut().find(same) {
                Some(s) => s.count += 1,
                None => starts[j].push(Start {
                    by: names[ci].clone(),
                    at,
                    backing,
                    per_call,
                    count: 1,
                }),
            }
        }
    }

    // Each instance's own allocation sites, then those of the instances it reaches.
    let own: Vec<Vec<AllocSite>> = (0..prog.fns.len())
        .map(|i| alloc_sites(prog, &prog.fns[i], notes_of(i), (&units, &index), sources))
        .collect();
    let foreign: HashMap<&str, Option<&str>> = (prog.foreign.iter())
        .map(|f| (f.name.as_str(), f.sym.as_deref()))
        .collect();
    let edges: Vec<Edges> = (0..prog.fns.len())
        .map(|i| callees(&prog.fns[i], notes_of(i), &index, &foreign))
        .collect();

    let mut fns = Vec::with_capacity(prog.fns.len());
    let mut totals = Totals::default();
    for &i in &order {
        let f = &prog.fns[i];
        let unit = &units[i];
        let is_clause = unit.kind.starts_with("clause");
        let kind = if f.step.is_some() {
            "suspending"
        } else if is_clause && unit.kind.contains("drive") {
            "drive clause"
        } else if is_clause {
            "in-place clause"
        } else {
            "plain"
        };
        let why = f.step.as_ref().map(|_| {
            let mut via = Vec::new();
            let mut visited = HashSet::new();
            let mut cur = i;
            loop {
                if let Some((what, at)) = own_suspension(cur) {
                    return Why {
                        what,
                        at: site(sources, at),
                        via,
                    };
                }
                visited.insert(cur);
                match linked_callee(cur).filter(|j| !visited.contains(j)) {
                    Some(j) => {
                        via.push(names[j].clone());
                        cur = j;
                    }
                    None => {
                        return Why {
                            what: if cur == i {
                                "it is a body a suspending handler drives or a task, run as a frame"
                                    .into()
                            } else {
                                format!("`{}` is run as a frame", names[cur])
                            },
                            at: None,
                            via,
                        };
                    }
                }
            }
        });
        let frame = f.step.as_ref().map(|st| {
            let (size, align) = layouts.type_layout(MirTy::Struct(st.frame));
            let mut starts = std::mem::take(&mut starts[i]);
            starts.sort_by(|a, b| (&a.at, &a.by).cmp(&(&b.at, &b.by)));
            Frame {
                size,
                align,
                starts,
            }
        });

        let allocs = own[i].clone();
        // Breadth first from the instance, so the reason an unknown verdict names is the
        // nearest one.
        let (reached, unfollowed) = {
            let (mut sites, mut through, mut first) = (0, 0, None);
            let mut seen = HashSet::from([i]);
            let mut work = VecDeque::from([i]);
            while let Some(j) = work.pop_front() {
                if first.is_none() {
                    first = (edges[j].unfollowed.first()).map(|u| u.text(&bases[j]));
                }
                for &k in &edges[j].to {
                    if seen.insert(k) {
                        if !own[k].is_empty() {
                            sites += own[k].len();
                            through += 1;
                        }
                        work.push_back(k);
                    }
                }
            }
            (Reached { sites, through }, first)
        };
        let allocates = match unfollowed {
            _ if !allocs.is_empty() || reached.sites > 0 => Allocates::Yes,
            Some(why) => Allocates::Unknown(why),
            None => Allocates::No,
        };
        let mut bounds: HashMap<Span, bool> = HashMap::new();
        for n in notes_of(i) {
            if let Note::Bounds { retained, at } = n {
                let r = bounds.entry(*at).or_insert(false);
                *r |= *retained;
            }
        }
        let mut retained: HashMap<Option<Site>, usize> = HashMap::new();
        let mut proved = 0;
        for (at, r) in &bounds {
            if *r {
                *retained.entry(site(sources, *at)).or_default() += 1;
            } else {
                proved += 1;
            }
        }
        let mut retained: Vec<(Option<Site>, usize)> = retained.into_iter().collect();
        retained.sort();
        let mut copies = block_moves(prog, f, sources, vec_mem);
        copies.sort();

        totals.instances += 1;
        totals.frames += usize::from(frame.is_some());
        totals.alloc_sites += allocs.len();
        totals.retained += retained.iter().map(|(_, n)| n).sum::<usize>();
        totals.proved += proved;
        totals.copies += copies.len();
        fns.push(FnCost {
            name: names[i].clone(),
            symbol: f.name.clone(),
            item: unit.item.clone(),
            unit: unit.kind.clone(),
            spec: unit.spec.clone(),
            at: places[i].clone(),
            instances: (unit.counted.as_deref())
                .and_then(|k| counts.get(k))
                .map(|c| (c.total, c.per_types)),
            kind,
            why,
            frame,
            allocates,
            allocs,
            reached,
            retained,
            proved,
            copies,
        });
    }
    Report {
        file: file.to_string(),
        threshold: COPY_THRESHOLD,
        fns,
        totals,
    }
}

/// The size and alignment of the frame of step function `func`, if it is one.
fn frame_layout(
    prog: &MirProgram,
    index: &HashMap<&str, usize>,
    func: &str,
) -> Option<(usize, usize)> {
    let st = prog.fns[*index.get(func)?].step.as_ref()?;
    Some(prog.layouts.type_layout(MirTy::Struct(st.frame)))
}

/// The allocation sites of `f`: the lowering's notes, the frames the frame pass takes there
/// with what each asks for, and the runtime calls that take or give back blocks (`rt_mem`),
/// one a distinct op, line and allocator, sorted.
fn alloc_sites(
    prog: &MirProgram,
    f: &MirFn,
    notes: &[Note],
    (units, index): (&[Unit], &HashMap<&str, usize>),
    sources: &SourceMap,
) -> Vec<AllocSite> {
    let mut allocs: HashMap<(Option<Site>, String, String), usize> = HashMap::new();
    for n in notes {
        if let Note::Alloc { op, by, at } = n {
            *allocs
                .entry((site(sources, *at), op.to_string(), by.clone()))
                .or_default() += 1;
        }
    }
    for (at, s) in located(f) {
        let (op, by) = match s {
            Stmt::Assign(_, Rvalue::HeapAllocFrame(func)) => {
                match frame_layout(prog, index, func) {
                    Some((size, _)) => {
                        let (asked, by) = pool_asked(size);
                        (format!("frame {size} bytes, {asked}"), by.into())
                    }
                    None => ("frame".into(), "the runtime's frame pool".into()),
                }
            }
            Stmt::Assign(_, Rvalue::ChunkFrame { backing, func, .. }) => {
                let op = frame_layout(prog, index, func).map_or("frame".into(), |(size, align)| {
                    format!("frame {size} bytes, {}", chunks_asked(size, align))
                });
                (op, backing_of(backing, units, index))
            }
            Stmt::RtCall { func, args, .. } => match rt_mem(*func) {
                RtMem::Nothing | RtMem::Noted => continue,
                RtMem::Frame => {
                    let op = match (func, &args[..]) {
                        (
                            RtFn::FrameChunkOver,
                            [_, _, _, _, Operand::Int(size), Operand::Int(align)],
                        ) => {
                            let (size, align) = (*size as usize, *align as usize);
                            format!("frame {size} bytes, {}", chunks_asked(size, align))
                        }
                        // A plain chunk the call it precedes does not hold its frame in
                        // (`frame::plain_chunks`).
                        _ => format!("frame chunk, 1 chunk of {}", crate::layout::FRAME_CHUNK.0),
                    };
                    (op, backing_of(&args[0], units, index))
                }
                RtMem::Backing => (func.name().into(), backing_of(&args[0], units, index)),
                RtMem::Owner(what) => (func.name().into(), what.into()),
                RtMem::Runtime => (func.name().into(), "runtime".into()),
            },
            Stmt::IrCall {
                func: IrFn::Comm, ..
            } => (RtFn::Comm.name().into(), "runtime".into()),
            _ => continue,
        };
        *allocs
            .entry((at.and_then(|s| site(sources, s)), op, by))
            .or_default() += 1;
    }
    let mut out: Vec<AllocSite> = (allocs.into_iter())
        .map(|((at, op, by), count)| AllocSite { at, op, by, count })
        .collect();
    out.sort();
    out
}

/// The instances `f` calls or starts directly, makes a closure of, hands the runtime as glue
/// (`Operand::FnAddr`) or runs the clause of by a suspending perform (`notes`), in the order
/// met, and what it calls that names no instance: a closure value, a linked extern (`foreign`),
/// a perform whose clause lowering did not make.
fn callees(
    f: &MirFn,
    notes: &[Note],
    index: &HashMap<&str, usize>,
    foreign: &HashMap<&str, Option<&str>>,
) -> Edges {
    let mut out = Edges::default();
    let mut unfollowed = Vec::new();
    let mut name = |n: &str| {
        if let Some(&j) = index.get(n) {
            out.to.push(j);
        }
    };
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        match s {
            Stmt::Call { callee, args, .. } => {
                match callee {
                    Callee::Fn(n) if index.contains_key(n.as_str()) => name(n),
                    Callee::Fn(n) => unfollowed.push(match foreign.get(n.as_str()) {
                        Some(Some(sym)) => Unfollowed::Extern(sym.to_string()),
                        Some(None) => Unfollowed::Pointer,
                        None => Unfollowed::Unnamed(n.clone()),
                    }),
                    Callee::Closure(_) => unfollowed.push(Unfollowed::Closure),
                }
                args.iter().for_each(|a| fn_addr(a, &mut name));
            }
            Stmt::StepStart { func, args, .. } => {
                name(func);
                args.iter().for_each(|a| fn_addr(a, &mut name));
            }
            Stmt::StepCall { func, .. } => name(func),
            Stmt::RtCall { args, .. } | Stmt::IrCall { args, .. } => {
                args.iter().for_each(|a| fn_addr(a, &mut name));
            }
            Stmt::Assign(_, Rvalue::Closure { func, .. }) => name(func),
            Stmt::Assign(_, Rvalue::Use(a)) => fn_addr(a, &mut name),
            Stmt::Assign(_, Rvalue::Aggregate(ops)) => {
                ops.iter().for_each(|a| fn_addr(a, &mut name))
            }
            _ => {}
        }
    }
    for n in notes {
        if let Note::Perform { op, clause } = n {
            match clause.as_deref().and_then(|c| index.get(c)) {
                Some(&j) => out.to.push(j),
                None => unfollowed.push(Unfollowed::Perform(op.clone())),
            }
        }
    }
    out.unfollowed = unfollowed;
    out
}

/// `name` of the function operand `a` names.
fn fn_addr(a: &Operand, name: &mut impl FnMut(&str)) {
    if let Operand::FnAddr(n) = a {
        name(n);
    }
}

/// A unit lowering made for no item, by what its symbol says it is: a closure, a `with` body, a
/// task, a `par` branch, a `dyn` call, drop or literal, the root entry, a foreign entry, glue.
fn helper_unit(f: &MirFn) -> Unit {
    let tail = f.name.strip_prefix("w.").unwrap_or(&f.name);
    let kind = [
        ("clos_", "closure"),
        ("with_body", "with body"),
        ("task", "task"),
        ("par", "par branch"),
        ("dyn", "dyn"),
        ("root", "root entry"),
        ("foreign_entry", "foreign entry"),
        ("glue", "glue dispatch"),
    ]
    .iter()
    .find(|(p, _)| tail.starts_with(p))
    .map_or("helper", |(_, k)| k);
    Unit {
        item: String::new(),
        counted: None,
        kind: kind.into(),
        spec: String::new(),
        at: None,
    }
}

/// Each local's assignments in `f`: the values a frame pointer may hold.
fn definitions(f: &MirFn) -> HashMap<u32, Vec<&Stmt>> {
    let mut out: HashMap<u32, Vec<&Stmt>> = HashMap::new();
    for s in f.blocks.iter().flat_map(|b| &b.stmts) {
        let dst = match s {
            Stmt::Assign(p, _) if p.proj.is_empty() => p.local.0,
            Stmt::RtCall { dst: Some(p), .. } if p.proj.is_empty() => p.local.0,
            _ => continue,
        };
        out.entry(dst).or_default().push(s);
    }
    out
}

/// The allocator a frame chunk's backing pair names (R-FrameAlloc): an arena, a pool, a user
/// handler's `alloc`, or a backing read at run time. The root's frames are heap frames, never
/// chunks, so no chunk names its backing.
fn backing_of(backing: &Operand, units: &[Unit], index: &HashMap<&str, usize>) -> String {
    match backing {
        Operand::RtAddr(RtFn::ArenaBacking) => "an arena".into(),
        Operand::RtAddr(RtFn::PoolBacking) => "a pool".into(),
        Operand::FnAddr(sym) => match index.get(sym.as_str()).map(|&j| &units[j]) {
            Some(u) => format!("handler `{}`", u.spec),
            None => "unknown".into(),
        },
        // Every other backing is a static one (`frame_src_of`, `backing_pair`): a task frame's
        // is its slots table's, read from the table.
        Operand::Place(_) => "the backing its slots table holds".into(),
        _ => "unknown".into(),
    }
}

/// Where the frame at operand `frame` of a start in `f`, of `(size, align)`, is, and whether
/// each call takes one: `f`'s call area, a local of `f` (in its frame when `f`
/// steps), the runtime's frame pool or a capability's backing per call with the blocks it asks
/// for, or `unknown`.
fn frame_backing(
    prog: &MirProgram,
    f: &MirFn,
    (defs, (size, align)): (&HashMap<u32, Vec<&Stmt>>, (usize, usize)),
    frame: &Operand,
    units: &[Unit],
    index: &HashMap<&str, usize>,
) -> (String, Option<bool>) {
    let chunked = |backing: &Operand| {
        let asked = chunks_asked(size, align);
        let by = backing_of(backing, units, index);
        (format!("{asked} from {by}, per call"), Some(true))
    };
    let local_place = |local: u32| -> (String, Option<bool>) {
        let area = match f.locals[local as usize] {
            MirTy::Struct(s) => prog.layouts[s].name.starts_with("area."),
            _ => false,
        };
        let in_frame = (f.step.as_ref()).is_some_and(|st| st.field_of[local as usize].is_some());
        let place = if in_frame {
            "the caller's frame"
        } else {
            "the caller's stack"
        };
        let what = if area {
            format!("the caller's call area, in {place}, shared by the calls it makes")
        } else {
            format!("a local of the caller, in {place}, one per start")
        };
        (what, Some(false))
    };
    let mut seen = HashSet::new();
    let mut cur = match frame {
        Operand::Place(p) if p.proj.is_empty() => p.local.0,
        _ => return ("unknown".into(), None),
    };
    loop {
        if !seen.insert(cur) {
            return ("unknown".into(), None);
        }
        let Some(ds) = defs.get(&cur) else {
            return ("unknown".into(), None);
        };
        let mut found: Vec<(String, Option<bool>)> = Vec::new();
        let mut next = None;
        for d in ds {
            let r = match d {
                Stmt::Assign(_, Rvalue::AddrOf(p)) => local_place(p.local.0),
                Stmt::Assign(_, Rvalue::HeapAllocFrame(_)) => {
                    let (asked, by) = pool_asked(size);
                    (format!("{asked} of {by}, per call"), Some(true))
                }
                Stmt::Assign(_, Rvalue::ChunkFrame { backing, .. }) => chunked(backing),
                Stmt::RtCall {
                    func: RtFn::FrameChunk | RtFn::FrameChunkOver,
                    args,
                    ..
                } => chunked(&args[0]),
                Stmt::Assign(_, Rvalue::Use(Operand::Place(p))) if p.proj.is_empty() => {
                    next = Some(p.local.0);
                    continue;
                }
                _ => ("unknown".into(), None),
            };
            if !found.contains(&r) {
                found.push(r);
            }
        }
        match (found.len(), next) {
            (0, Some(n)) => cur = n,
            (1, None) => return found.pop().expect("one"),
            _ => {
                // A task's frame: its table's backing where it has one, else the frame pool,
                // chosen at run time.
                let all: Vec<String> = found.into_iter().map(|(w, _)| w).collect();
                return (format!("chosen at run time: {}", all.join(" or ")), None);
            }
        }
    }
}

/// The block moves `llvm.rs` emits in `f` (`emit_block_move`, `emit_aligned_move`) of more
/// than `COPY_THRESHOLD` bytes, or of a length known only at run time, and the values passed
/// `byval`, which LLVM copies: an assignment, store or start argument of a value in memory,
/// an aggregate's field in memory, a result returned through `%out`, a `MemMove`. A result or
/// argument is in memory as it crosses a call (`abi_pass`: with `vec_mem`, a value holding a
/// vector too, and one aligned `PAGE_ALIGN`).
fn block_moves(prog: &MirProgram, f: &MirFn, sources: &SourceMap, vec_mem: bool) -> Vec<Copy> {
    let layouts = &prog.layouts;
    let size = |t: MirTy| layouts.type_layout(t).0;
    let in_mem = |t: MirTy| layouts.pass(t) == Pass::Mem;
    let crosses_in_mem =
        |t: MirTy| in_mem(t) || (vec_mem && layouts.holds_vector(t)) || layouts.page_aligned(t);
    let mut out = Vec::new();
    let mut push = |at: Option<Span>, bytes: Option<usize>, how: &'static str| {
        if bytes.is_none_or(|n| n > COPY_THRESHOLD) {
            out.push(Copy {
                at: at.and_then(|s| site(sources, s)),
                bytes,
                how,
            });
        }
    };
    for (at, s) in located(f) {
        match s {
            Stmt::Assign(dst, Rvalue::Use(Operand::Place(_))) if in_mem(dst.ty) => {
                push(at, Some(size(dst.ty)), "move");
            }
            Stmt::Assign(dst, Rvalue::Aggregate(fields)) if in_mem(dst.ty) => {
                for op in fields.iter().filter(|op| in_mem(op.ty())) {
                    push(at, Some(size(op.ty())), "field");
                }
            }
            Stmt::PtrStore { val, .. } if in_mem(val.ty()) => {
                push(at, Some(size(val.ty())), "store");
            }
            Stmt::MemMove { len, .. } => {
                let n = match len {
                    Operand::Fixed(_, n) => usize::try_from(*n).ok(),
                    _ => None,
                };
                push(at, n, "memmove");
            }
            // The root's `realloc_raw` copies the block inside the runtime (rt.c
            // `weir_rt_heap_realloc`): a move of a length known only at run time.
            Stmt::RtCall {
                func: RtFn::HeapRealloc,
                ..
            } => push(at, None, "memmove"),
            Stmt::StepStart { args, .. } => {
                for a in args.iter().filter(|a| in_mem(a.ty())) {
                    push(at, Some(size(a.ty())), "frame argument");
                }
            }
            // A call of a step function is a start by now (`frame::rewrite_calls`): every call
            // left passes a value in memory `byval`.
            Stmt::Call { args, .. } => {
                for a in args.iter().filter(|a| crosses_in_mem(a.ty())) {
                    push(at, Some(size(a.ty())), "byval argument");
                }
            }
            _ => {}
        }
    }
    if crosses_in_mem(f.ret) {
        for (at, t) in located_terms(f) {
            if let Terminator::Return { val: Some(_), .. } = t {
                push(at, Some(size(f.ret)), "result");
            }
        }
    }
    out
}

/// A count and its noun, `1 site`, `2 sites`.
fn count(n: usize, noun: &str) -> String {
    match n {
        1 => format!("1 {noun}"),
        _ => format!("{n} {noun}s"),
    }
}

fn at_text(at: &Option<Site>) -> String {
    at.as_ref()
        .map_or_else(|| "an unknown line".into(), Site::to_string)
}

impl Report {
    /// The text form: a header, then one fact a line, each line starting with its instance's
    /// name, then the totals.
    pub fn text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "cost report: {}, block moves over {} bytes",
            self.file, self.threshold
        );
        for c in &self.fns {
            let n = &c.name;
            let _ = write!(out, "{n}: {}", c.unit);
            if let Some(at) = &c.at {
                let _ = write!(out, " at {at}");
            }
            if !c.spec.is_empty() && c.spec != c.item {
                let _ = write!(out, ", {}", c.spec);
            }
            out.push('\n');
            let _ = writeln!(out, "{n} kind: {}", c.kind);
            let _ = match &c.allocates {
                Allocates::No => writeln!(out, "{n} allocates: no"),
                Allocates::Yes => writeln!(out, "{n} allocates: yes"),
                Allocates::Unknown(why) => writeln!(out, "{n} allocates: unknown ({why})"),
            };
            if let Some(w) = &c.why {
                let _ = write!(out, "{n} suspends: {}", w.what);
                if let Some(at) = &w.at {
                    let _ = write!(out, " at {at}");
                }
                if !w.via.is_empty() {
                    let via: Vec<String> = w.via.iter().map(|v| format!("`{v}`")).collect();
                    let _ = write!(out, ", via {}", via.join(", "));
                }
                out.push('\n');
            }
            if let Some(fr) = &c.frame {
                let _ = writeln!(out, "{n} frame: {} bytes, align {}", fr.size, fr.align);
                for s in &fr.starts {
                    let times = match s.count {
                        1 => String::new(),
                        k => format!(" ({k} starts)"),
                    };
                    let _ = writeln!(
                        out,
                        "{n} frame-start: by `{}` at {}{times}: {}",
                        s.by,
                        at_text(&s.at),
                        s.backing
                    );
                }
            }
            let _ = writeln!(out, "{n} allocs: {}", c.allocs.len());
            for a in &c.allocs {
                let times = if a.count > 1 {
                    format!(" ({} times)", a.count)
                } else {
                    String::new()
                };
                let _ = writeln!(
                    out,
                    "{n} alloc: {} at {} by {}{times}",
                    a.op,
                    at_text(&a.at),
                    a.by
                );
            }
            let r = &c.reached;
            let _ = write!(out, "{n} allocs-reached: {}", count(r.sites, "site"));
            if r.sites > 0 {
                let _ = write!(out, " in {}", count(r.through, "instance"));
            }
            out.push('\n');
            let retained: usize = c.retained.iter().map(|(_, k)| k).sum();
            let _ = writeln!(out, "{n} bounds: {retained} retained, {} proved", c.proved);
            for (at, k) in &c.retained {
                let _ = writeln!(
                    out,
                    "{n} bounds-check: {} ({})",
                    at_text(at),
                    count(*k, "site")
                );
            }
            let _ = writeln!(out, "{n} copies: {}", c.copies.len());
            for cp in &c.copies {
                let bytes = cp
                    .bytes
                    .map_or("a run-time length".into(), |b| format!("{b} bytes"));
                let _ = writeln!(out, "{n} copy: {} at {}, {bytes}", cp.how, at_text(&cp.at));
            }
            if let Some((total, per_types)) = c.instances
                && total > 1
            {
                let _ = writeln!(
                    out,
                    "{n} instances: {total} of `{}`, at most {per_types} under one choice of type arguments",
                    c.item
                );
            }
        }
        let t = &self.totals;
        let _ = writeln!(
            out,
            "totals: {}, {} suspending, {}, {} retained bounds checks, {} proved, {}",
            count(t.instances, "instance"),
            t.frames,
            count(t.alloc_sites, "allocation site"),
            t.retained,
            t.proved,
            count(t.copies, "block move")
        );
        out
    }

    /// The JSON form: the same facts as `text`, one object (docs/commands.md's schema).
    pub fn json(&self) -> Json {
        let at = |a: &Option<Site>| match a {
            Some(s) => Json::obj([
                ("file", Json::Str(s.file.clone())),
                ("line", Json::Int(i64::from(s.line))),
            ]),
            None => Json::Null,
        };
        let int = |n: usize| Json::Int(i64::try_from(n).unwrap_or(i64::MAX));
        let fns = (self.fns.iter())
            .map(|c| {
                let (verdict, why) = match &c.allocates {
                    Allocates::No => ("no", Json::Null),
                    Allocates::Yes => ("yes", Json::Null),
                    Allocates::Unknown(why) => ("unknown", Json::Str(why.clone())),
                };
                Json::obj([
                    ("name", Json::Str(c.name.clone())),
                    ("symbol", Json::Str(c.symbol.clone())),
                    ("item", Json::Str(c.item.clone())),
                    ("unit", Json::Str(c.unit.clone())),
                    ("spec", Json::Str(c.spec.clone())),
                    ("at", at(&c.at)),
                    (
                        "instances",
                        match c.instances {
                            Some((t, p)) => {
                                Json::obj([("total", int(t)), ("per_type_arguments", int(p))])
                            }
                            None => Json::Null,
                        },
                    ),
                    (
                        "allocates",
                        Json::obj([("verdict", Json::Str(verdict.into())), ("why", why)]),
                    ),
                    (
                        "allocs_reached",
                        Json::obj([
                            ("sites", int(c.reached.sites)),
                            ("instances", int(c.reached.through)),
                        ]),
                    ),
                    ("kind", Json::Str(c.kind.into())),
                    (
                        "suspends",
                        match &c.why {
                            Some(w) => Json::obj([
                                ("what", Json::Str(w.what.clone())),
                                ("at", at(&w.at)),
                                (
                                    "via",
                                    Json::Arr(w.via.iter().map(|v| Json::Str(v.clone())).collect()),
                                ),
                            ]),
                            None => Json::Null,
                        },
                    ),
                    (
                        "frame",
                        match &c.frame {
                            Some(f) => Json::obj([
                                ("bytes", int(f.size)),
                                ("align", int(f.align)),
                                (
                                    "starts",
                                    Json::Arr(
                                        (f.starts.iter())
                                            .map(|s| {
                                                Json::obj([
                                                    ("by", Json::Str(s.by.clone())),
                                                    ("at", at(&s.at)),
                                                    ("backing", Json::Str(s.backing.clone())),
                                                    (
                                                        "per_call",
                                                        s.per_call.map_or(Json::Null, Json::Bool),
                                                    ),
                                                    ("count", int(s.count)),
                                                ])
                                            })
                                            .collect(),
                                    ),
                                ),
                            ]),
                            None => Json::Null,
                        },
                    ),
                    (
                        "allocs",
                        Json::Arr(
                            (c.allocs.iter())
                                .map(|a| {
                                    Json::obj([
                                        ("op", Json::Str(a.op.clone())),
                                        ("at", at(&a.at)),
                                        ("by", Json::Str(a.by.clone())),
                                        ("count", int(a.count)),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                    (
                        "bounds",
                        Json::obj([
                            (
                                "retained",
                                Json::Arr(
                                    (c.retained.iter())
                                        .map(|(a, k)| {
                                            Json::obj([("at", at(a)), ("sites", int(*k))])
                                        })
                                        .collect(),
                                ),
                            ),
                            ("proved", int(c.proved)),
                        ]),
                    ),
                    (
                        "copies",
                        Json::Arr(
                            (c.copies.iter())
                                .map(|cp| {
                                    Json::obj([
                                        ("how", Json::Str(cp.how.into())),
                                        ("at", at(&cp.at)),
                                        ("bytes", cp.bytes.map_or(Json::Null, int)),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect();
        let t = &self.totals;
        Json::obj([
            ("file", Json::Str(self.file.clone())),
            ("copy_threshold", int(self.threshold)),
            ("functions", Json::Arr(fns)),
            (
                "totals",
                Json::obj([
                    ("instances", int(t.instances)),
                    ("suspending", int(t.frames)),
                    ("alloc_sites", int(t.alloc_sites)),
                    ("retained_checks", int(t.retained)),
                    ("proved_checks", int(t.proved)),
                    ("copies", int(t.copies)),
                ]),
            ),
        ])
    }
}
