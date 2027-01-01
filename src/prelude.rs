//! Built-in prelude and root handlers.

use std::sync::LazyLock;

use crate::syntax::{
    self, FileId, Ground, GroundAtom, HandlerDecl, Kind, PRELUDE_NAME, Program, RootEffect,
    SourceMap, Ty,
};

/// Effects, the `realtime` bound, the standard panic handlers and executors, written in Core W.
/// `migrate()` is an interpreter built-in that moves work to another simulated worker thread;
/// only a `strict` handler's suspending clause may `migrate()` (no ambient authority).
pub const PRELUDE: &str = r#"
effect Panic   { raise op panic(m: Str) -> !; }
effect Fatal   { terminal op fatal(m: Str) -> !; }
effect Process { terminal op abort() -> !; }
effect Throw<E: linear = Str> { raise op throw(e: E) -> !; }
effect Signal  { tail op store(m: Str) -> Unit; }
// Standard error (decision 4185): each op's text is a `stderr:` event of the run's trace, as a
// panic's message is; `write_bytes` writes bytes the program assembled (a path, a number), each
// byte outside well-formed UTF-8, and each NUL, as U+FFFD. `try_write` is `Stdout`'s.
effect Stderr {
    tail op write(m: Str) -> Unit;
    tail op write_bytes(b: &Slice u8) -> Unit;
    tail op try_write(b: &Slice u8) -> Result<Unit, Int>;
}
// Storage (design §4.2, decision 52): `alloc` hands out a block of at least `l.size` bytes of the
// instance's region aligned to `l.align`, `free` takes back a block an `alloc` returned, `resize`
// grows or shrinks `*m` in place to `l` or leaves it as it is. An `Alloc` is also its region's
// `Free`. A block is a linear `Mem[r]`, its address and its size, given back at most once; a
// `Layout` is a request safe code is handed and passes on, never makes, copies or stores
// (decision 653). A block that does not fit its request, or a `resize` that replaced the block,
// halts where it would become storage (decision 668).
struct Layout: forget { size: usize, align: usize }
effect Free    { tail op free(m: Mem[_]) -> Unit; }
effect Alloc : Free {
    fallible op alloc(l: Layout) -> Mem[_];
    tail op resize(m: &mut Mem[_], l: Layout) -> Unit;
}
effect Io      { once op readable() -> Unit; }
// Root authorities of the executor layer (systems.md §8): only the root implements them.
effect Reactor {}
// The blocking device authority: `sys_run` runs a device op on the calling strand (systems.md §11).
effect Sys {}
// The simulated network's authority (systems.md §16.4): `slot_submit[lb]` puts an op on the
// in-memory loopback network on every backend, and the program chooses which enabled op completes.
effect Loopback {}
// Starting threads and what they are like (decision 17271): `name_errno` and `pin_errno` act on the
// calling thread, whose name and CPUs a thread it starts begins with; `cpus_errno` writes the calling
// thread's as a mask, bit `i % 8` of byte `i / 8` for CPU `i`, and answers how many bytes that
// takes; `stack_size` says the least stack of the threads started from here on, and `threads_refused`
// how many branches of a `par` the system had no thread for; `cpu_quota`, how many CPUs' time the
// process may use, 0 for any.
effect Threads {
    tail op start() -> Unit;
    tail op name_errno(name: &Slice u8) -> Result<Unit, Int>;
    tail op pin_errno(cpus: &Slice u8) -> Result<Unit, Int>;
    tail op cpus_errno(b: &mut Slice u8) -> Result<usize, Int>;
    tail op stack_size(bytes: usize) -> Unit;
    tail op threads_refused() -> usize;
    tail op cpu_quota() -> usize;
}
effect Lock    { tail op with_lock(m: &Mutex[Int], f: fn(&mut Int) -> Int within edges {A}) -> Int; }
// The process's arguments, environment and exit status (systems.md §11.13, decisions 4135, 4136).
struct ExitCode: forget copy { code: u8 }
effect Env {
    tail op arg(i: usize, b: &mut Slice u8) -> Result<usize, Int>;
    tail op var(name: &Slice u8, b: &mut Slice u8) -> Result<usize, Int>;
    tail op var_at(i: usize, b: &mut Slice u8) -> Result<usize, Int>;
    tail op program(b: &mut Slice u8) -> Result<usize, Int>;
}
effect Exit    { raise op exit(code: u8) -> !; }

// Standard output (decision 4030): the root writes each op's bytes to the process's stdout,
// which `weir run` prints before the outcome. `write` and `write_bytes` answer nothing: a
// failure they meet natively is kept for the next `try_write`, a closed pipe ends the process
// by SIGPIPE, and a failure no `try_write` answered fails the run (decision 14690).
// `try_write` writes `b` after what the root holds and pushes it all to the stream, answering
// the errno of the first write that failed since the last `try_write`, `b`'s included (`b` is
// not written after an earlier one); it never ends the process. A captured stream never fails.
effect Stdout {
    tail op write(s: Str) -> Unit;
    tail op write_bytes(b: &Slice u8) -> Unit;
    tail op try_write(b: &Slice u8) -> Result<Unit, Int>;
}

// Standard input (decision 4502): the root reads the process's stdin through a buffer of its
// own. `read` copies the next bytes there are into `b`, as many as fit; `read_line` those up to
// and including the next `\n`, as many as fit. Each answers the count, 0 at the end of the
// input, or the errno of a failed read.
effect Stdin {
    tail op read(b: &mut Slice u8) -> Result<usize, Int>;
    tail op read_line(b: &mut Slice u8) -> Result<usize, Int>;
}

// Whether each standard stream is a terminal (systems.md §28.2): a program that colours or lays
// out what it prints for a reader asks `stdout`. False for a pipe, a file or a closed stream, and
// in every run whose streams the interpreter or `--report` captures. `columns` and `rows` are the
// size of the first of stdout, stderr and stdin that is a terminal, 0 where none is or it says none.
effect Terminal {
    tail op stdin() -> Bool;
    tail op stdout() -> Bool;
    tail op stderr() -> Bool;
    tail op columns() -> usize;
    tail op rows() -> usize;
}

// CPU features as capabilities (systems.md §18.4, decision 9460). The root's `Cpu` answers
// whether the CPU running the program has a feature, an answer fixed for the run. A capability
// of a feature effect is the proof that the CPU has the feature, and a function taking one is
// compiled with it. Only the prelude's `Has…` handlers implement a feature effect (W-Root
// clause 1); installing one asks the `Cpu` it is given and halts where the CPU lacks the
// feature. `Avx2` includes `Sse42` and `Avx512` includes `Avx2`, as the instruction sets do.
// `Isa`, which each vector feature includes, is the instruction set a function is compiled for,
// whichever it is: a function taking one has an instance per level it is called at, and
// `Widest` (below) supplies the widest level the CPU has with no `Cpu`. Its one op, `level`,
// answers which level that is, a constant of each instance that no handler writes a clause for
// (natively the instance's, under the interpreter the widest `Widest` tries that `WEIR_CPU`
// names), so a kernel chooses its algorithm by level with no test in its loop.
effect Cpu {
    tail op sse42() -> Bool;
    tail op avx2() -> Bool;
    tail op bmi2() -> Bool;
    tail op avx512() -> Bool;
}
enum IsaLevel: forget copy { Baseline, X86V2, X86V3, X86V4 }
effect Isa { tail op level() -> IsaLevel; }
effect Sse42 : Isa {}
effect Avx2 : Sse42 {}
effect Bmi2 {}
effect Avx512 : Avx2 {}

// No heap, no blocking, no I/O, no thread, no divergence, no foreign code; may halt and abort
// (effect-bounds.md §4.5).
limit realtime = ground { halt } edges { A };
// May abort, never pauses: anything else goes.
limit nopause = edges { A };
enum Option<T: linear>: forget copy { Some(T), None }
enum Result<T: linear, E: linear>: forget copy { Ok(T), Err(E) }
enum Ordering: forget copy { Relaxed, Acquire, Release, AcqRel, SeqCst }

handler PanicIsFatal[f: Fatal] for Panic { terminal panic(m: Str) { f.fatal(m) } }
handler RtFailsafe[a: Signal, p: Process] for Panic { terminal panic(m: Str) { a.store("fault"); p.abort() } }

// Executors: the migrating handler of `Io` declares the policy (design §6.5).
handler WorkStealing for Io shared strict { once readable() cont k { migrate(); resume k(()) } }
handler LocalExecutor for Io shared { once readable() cont k { resume k(()) } }
handler HasSse42[c: Cpu] for Sse42 {}
handler HasAvx2[c: Cpu] for Avx2 {}
handler HasBmi2[c: Cpu] for Bmi2 {}
handler HasAvx512[c: Cpu] for Avx512 {}
handler Widest for Isa {}
"#;

/// `PRELUDE` as `syntax::parse_into` parses it into an empty program, parsed once per process:
/// its text is constant, so the program is, and so are the item anchors the parse hands a
/// `SourceMap` (they depend on the program's items alone).
struct ParsedPrelude {
    program: Program,
    /// `program` with its homes filled (`fill_homes`).
    filled: Program,
    anchors: Vec<u32>,
}

static PARSED: LazyLock<ParsedPrelude> = LazyLock::new(|| {
    let mut program = Program::default();
    let anchors =
        syntax::parse_anchored(&mut program, FileId::Prelude, PRELUDE).expect("prelude parses");
    let mut filled = program.clone();
    syntax::fill_homes(&mut filled);
    ParsedPrelude {
        program,
        filled,
        anchors,
    }
});

/// Registers the prelude in `sm` as `syntax::parse_into` does: its text, and its items' anchors
/// after those `sm` holds.
fn register(sm: &mut SourceMap) -> &'static ParsedPrelude {
    let parsed = &*PARSED;
    sm.add(FileId::Prelude, PRELUDE_NAME, PRELUDE);
    sm.anchor_items(&parsed.anchors);
    parsed
}

/// The prelude parsed into `sm` (`syntax::parse_into` of it into an empty program).
pub fn prelude_into(sm: &mut SourceMap) -> &'static Program {
    &register(sm).program
}

/// `prelude_into`, with the program's homes filled.
pub fn filled_prelude_into(sm: &mut SourceMap) -> &'static Program {
    &register(sm).filled
}

/// Whether `h` is a prelude executor whose `once` suspensions `explore` may cancel (core.md §4).
/// Their clauses always resume, so without this ghost choice the A edge of `Io.readable` is never
/// taken.
pub fn cancelling_executor(h: &HandlerDecl) -> bool {
    h.span.file == FileId::Prelude && matches!(h.name.as_str(), "WorkStealing" | "LocalExecutor")
}

/// A CPU feature a capability proves (systems.md §18.4, decision 9460): an x86-64 instruction
/// set beyond the baseline, its prelude effect, the `Cpu` op answering it and the handler whose
/// installation asks that op. Together they are the psABI's levels, so code holding a level's
/// tokens is compiled as `--target-cpu` at that level compiles it: `Sse42` is x86-64-v2,
/// `Avx2` with `Bmi2` x86-64-v3, `Avx512` with them x86-64-v4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Feature {
    /// SSE4.2, what it implies (SSE3, SSSE3's `pshufb`, SSE4.1) and POPCNT.
    Sse42,
    /// AVX2, what it implies (AVX, SSE4.2), FMA, F16C and MOVBE: 32-byte integer vectors.
    Avx2,
    /// BMI1, BMI2 and LZCNT (`tzcnt`, `blsr`, `pext`, `pdep`, `bzhi`, `lzcnt`).
    Bmi2,
    /// AVX-512 F, CD, BW, DQ and VL, x86-64-v4's set: 64-byte vectors and mask registers.
    Avx512,
}

impl Feature {
    pub const ALL: [Feature; 4] = [
        Feature::Sse42,
        Feature::Avx2,
        Feature::Bmi2,
        Feature::Avx512,
    ];

    /// Its prelude effect.
    pub const fn effect(self) -> &'static str {
        match self {
            Feature::Sse42 => "Sse42",
            Feature::Avx2 => "Avx2",
            Feature::Bmi2 => "Bmi2",
            Feature::Avx512 => "Avx512",
        }
    }
    /// The `Cpu` op answering it, also its name in `WEIR_CPU` (docs/commands.md).
    pub const fn op(self) -> &'static str {
        match self {
            Feature::Sse42 => "sse42",
            Feature::Avx2 => "avx2",
            Feature::Bmi2 => "bmi2",
            Feature::Avx512 => "avx512",
        }
    }
    /// The prelude handler implementing its effect.
    pub const fn handler(self) -> &'static str {
        match self {
            Feature::Sse42 => "HasSse42",
            Feature::Avx2 => "HasAvx2",
            Feature::Bmi2 => "HasBmi2",
            Feature::Avx512 => "HasAvx512",
        }
    }
    /// Its bit in a `CpuSet`, and in the native runtime's word of detected features.
    pub const fn bit(self) -> u8 {
        1 << self as u8
    }
    /// The feature of prelude effect `name`.
    pub fn of_effect(name: &str) -> Option<Feature> {
        Feature::ALL.into_iter().find(|f| f.effect() == name)
    }
    /// The feature `Cpu` op `name` answers.
    pub fn of_op(name: &str) -> Option<Feature> {
        Feature::ALL.into_iter().find(|f| f.op() == name)
    }
    /// The feature a prelude handler `h` gives: W-Root clause 1 leaves the prelude's the only
    /// handlers of a feature effect, so the effect, not the handler's name, says which.
    pub fn of_handler(h: &HandlerDecl) -> Option<Feature> {
        let prelude = h.span.file == FileId::Prelude;
        (Feature::ALL.into_iter()).find(|f| prelude && f.effect() == h.effect)
    }
    /// The halt where its handler is installed on a CPU lacking it.
    pub fn lacked(self) -> String {
        format!("the CPU lacks `{}`", self.effect())
    }
}

impl std::fmt::Display for Feature {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.effect())
    }
}

/// The prelude effect of the instruction set a function is compiled for (systems.md §18.4
/// "Dispatch without a `Cpu`"): included by every vector feature, so a feature's token serves
/// it; its one op answers the level ([`IsaLevel`]).
pub const ISA: &str = "Isa";

/// Whether `h` is the prelude's `Widest`, the handler of `Isa` whose body runs at the widest
/// [`Level`] the CPU has. It tests nothing a program can observe and never halts, so it takes
/// no `Cpu`: natively its body has an instance per level, under the interpreter one.
pub fn is_widest(h: &HandlerDecl) -> bool {
    h.span.file == FileId::Prelude && h.name == "Widest"
}

/// Whether `op` of a capability of prelude handler `h` is `Isa.level`, which `h` answers with
/// no clause: `Widest` and every `Has…` handler of an effect including `Isa` (W-Root clause 9).
pub fn answers_isa_level(h: &HandlerDecl, op: &str) -> bool {
    op == IsaLevel::OP
        && (is_widest(h) || Feature::of_handler(h).is_some_and(|f| f != Feature::Bmi2))
}

/// The prelude's `enum IsaLevel`, what `Isa.level()` answers: the x86-64 psABI level a
/// capability's holder is compiled for, by the features it holds (systems.md §18.4 "A kernel
/// chosen by level"). Another target's code is `Baseline`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IsaLevel {
    Baseline,
    X86V2,
    X86V3,
    X86V4,
}

impl IsaLevel {
    /// The op of `Isa` answering it.
    pub const OP: &str = "level";
    /// Every level, the narrowest first.
    pub const ALL: [IsaLevel; 4] = [
        IsaLevel::Baseline,
        IsaLevel::X86V2,
        IsaLevel::X86V3,
        IsaLevel::X86V4,
    ];

    /// Its variant's name in the prelude.
    pub const fn variant(self) -> &'static str {
        match self {
            IsaLevel::Baseline => "Baseline",
            IsaLevel::X86V2 => "X86V2",
            IsaLevel::X86V3 => "X86V3",
            IsaLevel::X86V4 => "X86V4",
        }
    }

    /// The level of code holding the features `has` answers present: x86-64-v3 is `Avx2` with
    /// `Bmi2` ([`Level::V3`]), v4 that with `Avx512`, v2 `Sse42`.
    pub fn of(has: impl Fn(Feature) -> bool) -> IsaLevel {
        let v3 = Level::V3.features().iter().all(|&f| has(f));
        match (v3 && has(Feature::Avx512), v3, has(Feature::Sse42)) {
            (true, _, _) => IsaLevel::X86V4,
            (_, true, _) => IsaLevel::X86V3,
            (_, _, true) => IsaLevel::X86V2,
            _ => IsaLevel::Baseline,
        }
    }

    /// The interpreter's one level, every capability's: the widest of [`Level::WIDEST`] that
    /// the run's `cpu` has, else the baseline, as `Widest` chooses natively.
    pub fn interpreted(cpu: CpuSet) -> IsaLevel {
        IsaLevel::of(|f| f != Feature::Avx512 && cpu.has(f))
    }
}

/// An x86-64 psABI level above the baseline, by the features that prove it: what a `Widest`
/// body is compiled for where the CPU has every one of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level(&'static [Feature]);

impl Level {
    /// x86-64-v2.
    pub const V2: Level = Level(&[Feature::Sse42]);
    /// x86-64-v3.
    pub const V3: Level = Level(&[Feature::Avx2, Feature::Bmi2]);
    /// The levels `Widest` tries, the widest first; the build's baseline is what is left.
    /// `Avx512` is not among them: 512-bit code lowers the clock of the Intel cores before Ice
    /// Lake, so it waits for a host to measure it on.
    pub const WIDEST: [Level; 2] = [Level::V3, Level::V2];

    /// The features a CPU at the level has, each asked of the runtime.
    pub const fn features(self) -> &'static [Feature] {
        self.0
    }
}

/// The features a run's `Cpu` answers present: under the interpreter the set `WEIR_CPU` names,
/// every feature when it is unset (decision 9462).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuSet(u8);

impl CpuSet {
    pub const ALL: CpuSet = CpuSet(0b1111);
    pub const NONE: CpuSet = CpuSet(0);

    pub const fn has(self, f: Feature) -> bool {
        self.0 & f.bit() != 0
    }
    /// `WEIR_CPU`'s value: `all`, `none`, or features by their `Cpu` op's name separated by
    /// commas. A feature brings those its effect includes (`avx2` brings `sse42`).
    pub fn parse(s: &str) -> Result<CpuSet, String> {
        match s.trim() {
            "all" => return Ok(CpuSet::ALL),
            "none" | "" => return Ok(CpuSet::NONE),
            _ => {}
        }
        let mut set = 0u8;
        for name in s.split(',').map(str::trim) {
            let f = Feature::of_op(name).ok_or_else(|| {
                format!(
                    "`WEIR_CPU` names `{name}`, which is no feature: `all`, `none`, or any of `sse42`, `avx2`, `bmi2`, `avx512` separated by commas"
                )
            })?;
            set |= f.bit();
            set |= match f {
                Feature::Avx512 => Feature::Avx2.bit() | Feature::Sse42.bit(),
                Feature::Avx2 => Feature::Sse42.bit(),
                Feature::Sse42 | Feature::Bmi2 => 0,
            };
        }
        Ok(CpuSet(set))
    }
    /// The set `WEIR_CPU` names in this process's environment, every feature when unset.
    pub fn from_env() -> Result<CpuSet, String> {
        match std::env::var("WEIR_CPU") {
            Ok(s) => CpuSet::parse(&s),
            Err(_) => Ok(CpuSet::ALL),
        }
    }
}

/// The halt where a handler's `alloc` returned a block smaller or less aligned than its request
/// (decision 668).
pub const UNFIT_BLOCK: &str = "an allocator returned a block that does not fit its request";
/// The halt where a handler's `resize` put another block in place of the one it was lent.
pub const REPLACED_BLOCK: &str = "an allocator's `resize` replaced the block it was lent";

/// A handler supplied by the root Δ to `main`.
pub struct RootHandler {
    pub effect: RootEffect,
    pub kinds: &'static [(&'static str, Kind)],
    /// The ground atoms its own clauses charge (R-BoundSupply); `ground` adds those of the root
    /// handlers it runs.
    pub own: Ground,
    /// The root handlers its clauses run (`Panic` runs `Fatal`, `Fatal` the heap and stderr).
    pub runs: &'static [RootEffect],
}

pub const HEAP: &str = "heap";

/// The root `Alloc`'s clauses: `alloc` infallible (process abort), and the `free` and `resize`
/// it includes (design decision 52).
const ALLOC_KINDS: &[(&str, Kind)] = &[
    ("free", Kind::Tail),
    ("alloc", Kind::Tail),
    ("resize", Kind::Tail),
];

/// The root `Threads`' clauses.
const THREADS_KINDS: &[(&str, Kind)] = &[
    ("start", Kind::Tail),
    ("name_errno", Kind::Tail),
    ("pin_errno", Kind::Tail),
    ("cpus_errno", Kind::Tail),
    ("stack_size", Kind::Tail),
    ("threads_refused", Kind::Tail),
    ("cpu_quota", Kind::Tail),
];

const fn handler(
    effect: RootEffect,
    kinds: &'static [(&'static str, Kind)],
    (own, runs): (Ground, &'static [RootEffect]),
) -> RootHandler {
    RootHandler {
        effect,
        kinds,
        own,
        runs,
    }
}

impl RootHandler {
    /// Its clause row (R-BoundSupply): the ground atoms its clauses charge and those of every
    /// root handler they run, transitively. A root handler performs on no capability a bound's
    /// names could hold, so the row is ground atoms alone.
    pub fn ground(&self) -> Ground {
        (self.runs.iter())
            .filter_map(|e| ROOT.iter().find(|r| r.effect == *e))
            .fold(self.own, |g, r| g.union(r.ground()))
    }
}

const NONE: Ground = Ground::NONE;
const HALT: Ground = Ground::of(&[GroundAtom::Halt]);
const BLOCK: Ground = Ground::of(&[GroundAtom::Block]);
/// The process heap: a lock, and the out-of-memory halt.
const HEAP_ROW: Ground = Ground::of(&[GroundAtom::Heap, GroundAtom::Block, GroundAtom::Halt]);
/// OS-level I/O, which blocks.
const IO: Ground = Ground::of(&[GroundAtom::Io, GroundAtom::Block]);
/// The process heap taken or given back where no clause runs, under its lock.
const HEAP_BLOCK: Ground = Ground::of(&[GroundAtom::Heap, GroundAtom::Block]);

#[rustfmt::skip]
const ROOT: &[RootHandler] = &[
    // panic_is_fatal at the root: reports through the root Fatal, which formats on the heap and
    // writes to stderr, each of which blocks (decision 5425).
    // panic_is_fatal at the root: reports through the root Fatal (decision 5425).
    handler(RootEffect::Panic, &[("panic", Kind::Terminal)], (NONE, &[RootEffect::Fatal])),
    // Formats the message on the heap, writes it to stderr and ends the process.
    handler(RootEffect::Fatal, &[("fatal", Kind::Terminal)], (HALT, &[RootEffect::Alloc, RootEffect::Stderr])),
    // Natively the halt waits for no other thread: no lock it may hold, no `atexit`, `_exit`
    // (rt.c `weir_rt_halt`, decision 5720).
    handler(RootEffect::Process, &[("abort", Kind::Terminal)], (HALT, &[])),
    // An abort to the root Throw handler unwinds all of `main`: the `unwind` outcome.
    handler(RootEffect::Throw, &[("throw", Kind::Raise)], (NONE, &[])),
    handler(RootEffect::Signal, &[("store", Kind::Tail)], (NONE, &[])),
    // A closed pipe ends the process by SIGPIPE, the reader's doing, not a halt the row holds.
    handler(RootEffect::Stderr, &[("write", Kind::Tail), ("write_bytes", Kind::Tail), ("try_write", Kind::Tail)], (IO, &[])),
    handler(RootEffect::Stdout, &[("write", Kind::Tail), ("write_bytes", Kind::Tail), ("try_write", Kind::Tail)], (IO, &[])),
    // A read waits for the input on the calling thread.
    handler(RootEffect::Stdin, &[("read", Kind::Tail), ("read_line", Kind::Tail)], (IO, &[])),
    // Asking a descriptor what it is waits for nothing.
    handler(RootEffect::Terminal, &[("stdin", Kind::Tail), ("stdout", Kind::Tail), ("stderr", Kind::Tail)], (NONE, &[])),
    // The heap with the process-abort default declares `alloc` at kind `fn` (design §4.8).
    handler(RootEffect::Alloc, ALLOC_KINDS, (HEAP_ROW, &[])),
    handler(RootEffect::Free, &[("free", Kind::Tail)], (HEAP_ROW, &[])),
    // The root `Reactor` is a capability only: the device built-ins drive it (systems.md §11).
    handler(RootEffect::Reactor, &[], (IO, &[])),
    // The root `Sys` is a capability only: `sys_run` drives the device on the calling strand.
    handler(RootEffect::Sys, &[], (IO, &[])),
    // The root `Loopback` is a capability only: the device built-ins put ops on the simulated
    // network with it, and `slot_reap_at` completes the one the program picks (systems.md §16.4).
    handler(RootEffect::Loopback, &[], (IO, &[])),
    // Starts an OS thread, whose stack and record come from the heap under its lock.
    handler(RootEffect::Threads, THREADS_KINDS, (Ground::of(&[GroundAtom::Thread]).union(HEAP_BLOCK), &[])),
    handler(RootEffect::Lock, &[("with_lock", Kind::Tail)], (BLOCK, &[])),
    // Reading the process's arguments and variables blocks on nothing.
    handler(RootEffect::Env, &[("arg", Kind::Tail), ("var", Kind::Tail), ("var_at", Kind::Tail), ("program", Kind::Tail)], (NONE, &[])),
    // An exit to the root unwinds all of `main`: the `exit` outcome.
    handler(RootEffect::Exit, &[("exit", Kind::Raise)], (NONE, &[])),
    // The CPU's features, read from what the runtime detected at start-up (systems.md §18.4).
    handler(RootEffect::Cpu, &[("sse42", Kind::Tail), ("avx2", Kind::Tail), ("bmi2", Kind::Tail), ("avx512", Kind::Tail)], (NONE, &[])),
];

/// R-GroundCharge: what `par` charges where it runs: it starts OS threads and takes their
/// records from the heap, under its lock.
pub const PAR_GROUND: Ground =
    Ground::of(&[GroundAtom::Thread, GroundAtom::Heap, GroundAtom::Block]);

/// The root handler of `main`'s capability parameter of `effect<args>` (defaults filled):
/// the root's `Throw` is `Throw<Str>`, and no other root effect takes type arguments.
pub fn root(effect: &str, args: &[Ty]) -> Option<&'static RootHandler> {
    let r = ROOT.iter().find(|r| r.effect.name() == effect)?;
    let instance = args.is_empty() || (r.effect == RootEffect::Throw && args == [Ty::Str]);
    instance.then_some(r)
}

/// The region of a `const` initialiser's `_` (systems.md §12.2): its storage ends with the
/// evaluation, and a frozen value reaches none of it.
pub const CT: &str = "ct";

/// The compile-time root (systems.md §12.2): the handlers a `const` initialiser's capabilities
/// are, and nothing else. `Alloc` and `Free` serve `ct`; `Panic` halts the evaluation, whose
/// message is R-Comptime's diagnostic.
#[rustfmt::skip]
pub const COMPTIME: &[RootHandler] = &[
    handler(RootEffect::Alloc, ALLOC_KINDS, (NONE, &[])),
    handler(RootEffect::Free, &[("free", Kind::Tail)], (NONE, &[])),
    handler(RootEffect::Panic, &[("panic", Kind::Terminal)], (NONE, &[])),
];

/// The compile-time root's handler of `effect`, if it supplies one.
pub fn comptime_root(effect: &str) -> Option<&'static RootHandler> {
    COMPTIME.iter().find(|r| r.effect.name() == effect)
}

/// Every effect the run-time root supplies, in declaration order.
pub fn root_effects() -> impl Iterator<Item = RootEffect> {
    ROOT.iter().map(|r| r.effect)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `RootEffect::ALL`, which `RootEffect::from_name` searches, lists the root effects in
    /// `ROOT`'s order, one handler each.
    #[test]
    fn root_effects_are_root_order() {
        let root: Vec<RootEffect> = ROOT.iter().map(|r| r.effect).collect();
        assert_eq!(root, RootEffect::ALL);
    }

    /// The root rows are closed (each holds the row of every root handler it runs) and are the
    /// table of effect-bounds.md §4.4.
    #[test]
    fn root_rows_are_closed() {
        for table in [ROOT, COMPTIME] {
            for r in table {
                for e in r.runs {
                    let run = ROOT
                        .iter()
                        .find(|n| n.effect == *e)
                        .expect("a root handler");
                    assert!(
                        run.ground().subset(r.ground()),
                        "the root `{}` runs `{e}` but lacks its {}",
                        r.effect,
                        run.ground()
                    );
                }
            }
        }
        use GroundAtom::*;
        let table: &[(&[RootEffect], &[GroundAtom])] = &[
            (
                &[
                    RootEffect::Throw,
                    RootEffect::Exit,
                    RootEffect::Signal,
                    RootEffect::Env,
                    RootEffect::Cpu,
                    RootEffect::Terminal,
                ],
                &[],
            ),
            (&[RootEffect::Process], &[Halt]),
            (&[RootEffect::Lock], &[Block]),
            (
                &[
                    RootEffect::Stdout,
                    RootEffect::Stderr,
                    RootEffect::Stdin,
                    RootEffect::Sys,
                    RootEffect::Reactor,
                    RootEffect::Loopback,
                ],
                &[Io, Block],
            ),
            (&[RootEffect::Alloc, RootEffect::Free], &[Heap, Block, Halt]),
            (&[RootEffect::Threads], &[Thread, Heap, Block]),
            (
                &[RootEffect::Fatal, RootEffect::Panic],
                &[Heap, Block, Io, Halt],
            ),
        ];
        let mut seen = 0;
        for (effects, row) in table {
            for e in *effects {
                let r = ROOT
                    .iter()
                    .find(|r| r.effect == *e)
                    .expect("a root handler");
                assert_eq!(r.ground(), Ground::of(row), "the root `{e}`'s row");
                seen += 1;
            }
        }
        assert_eq!(seen, ROOT.len(), "every root handler is in the table");
    }
}
