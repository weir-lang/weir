//! Type-directed random Core W program generator, shared by the `generate` sweep and the
//! `fuzz/` AFL target. Every decision is drawn from a [`Source`], so the same generator runs
//! from a seed, from a Hegel test case or from fuzzer bytes.

use std::collections::{BTreeMap, BTreeSet};

use crate::common::Rng;
use crate::common::unused::drop_unused_caps;

mod align;
mod float;
mod holes;
mod inline;

pub use holes::HOLES;
pub mod io;
pub mod judge;
pub mod kernel;
mod simd;

use align::ASet;
use float::Fl;
use simd::Shape;

// ---------------------------------------------------------------- choices

/// Where the generator's decisions come from. Choice 0 (an index of 0, `false`) is the
/// simplest option, so shrinkers that lower choices toward 0 simplify the program.
pub trait Source {
    /// An index in `0..n`; 0 when `n <= 1`.
    fn below(&mut self, n: usize) -> usize;

    /// True with probability `p`.
    fn chance(&mut self, p: f64) -> bool;

    /// Opens a group of choices a structure-aware shrinker may delete as a unit.
    fn span_start(&mut self, _label: u64) {}

    /// Closes the innermost `span_start`.
    fn span_end(&mut self) {}

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }

    /// Index chosen with probability proportional to `w`.
    fn weighted(&mut self, w: &[u32]) -> usize {
        let total: u32 = w.iter().sum();
        let mut x = self.below(total.max(1) as usize) as u32;
        for (i, &wi) in w.iter().enumerate() {
            if x < wi {
                return i;
            }
            x -= wi;
        }
        0
    }
}

impl<S: Source> Source for &mut S {
    fn below(&mut self, n: usize) -> usize {
        (**self).below(n)
    }

    fn chance(&mut self, p: f64) -> bool {
        (**self).chance(p)
    }

    fn span_start(&mut self, label: u64) {
        (**self).span_start(label);
    }

    fn span_end(&mut self) {
        (**self).span_end();
    }
}

/// Seeded splitmix64: the sweep's source. A seed names a program only at one revision of the
/// generator: any change to its draws shifts every later seed.
pub struct SplitMix(Rng);

impl SplitMix {
    pub fn new(seed: u64) -> SplitMix {
        SplitMix(Rng::new(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) ^ 0x5157))
    }
}

impl Source for SplitMix {
    fn below(&mut self, n: usize) -> usize {
        self.0.below(n)
    }

    fn chance(&mut self, p: f64) -> bool {
        (self.0.next() >> 11) as f64 / (1u64 << 53) as f64 <= p && p > 0.0
    }
}

/// Choices decoded from a byte string (a fuzzer input); an exhausted input reads as zeros.
pub struct Bytes<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Bytes<'a> {
    pub fn new(data: &'a [u8]) -> Bytes<'a> {
        Bytes { data, pos: 0 }
    }

    fn byte(&mut self) -> u8 {
        let b = self.data.get(self.pos).copied().unwrap_or(0);
        self.pos += 1;
        b
    }
}

impl Source for Bytes<'_> {
    fn below(&mut self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        // As few bytes as the range needs, so one fuzzer byte flip changes one choice.
        let mut x = 0usize;
        let mut span = 1usize;
        while span < n {
            x = x << 8 | self.byte() as usize;
            span = span.saturating_mul(256);
        }
        x % n
    }

    fn chance(&mut self, p: f64) -> bool {
        forced(p).unwrap_or_else(|| f64::from(self.byte()) >= 256.0 * (1.0 - p))
    }
}

/// `chance(p)`'s value when `p` leaves nothing to choose: sources that record or replay
/// choices draw only where it is `None`.
pub fn forced(p: f64) -> Option<bool> {
    (p <= 0.0 || p >= 1.0).then_some(p >= 1.0)
}

/// Span labels, one per kind of deletable unit.
const SPAN_STMT: u64 = 1;
const SPAN_HELPER: u64 = 2;
const SPAN_EXPR: u64 = 3;
const SPAN_BLOCK: u64 = 4;

// ---------------------------------------------------------------- model

/// Generator-level types. Region-indexed types carry an index into `Gen::regions`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    Int,
    Ref,
    MutInt,
    MutRef,
    /// `&mut S` (false) or `&mut SC` (true).
    MutS(bool),
    /// `S` (false, moves) or `SC` (true, `copy`), both `{ r: &Int }`.
    S(bool),
    P,
    W,
    N,
    RefN(usize),
    RefL(usize),
    RefG(usize),
    Home(usize),
    BoxN(usize),
    Owner(usize),
    FnInt,
    FnRef,
    FnArg,
    FnStore,
    FnUnit,
    Tok,
    Guard,
    Queue,
    /// `Rc[Int]`: moves, not portable.
    Rc,
    /// `Arc[Int]`: moves, portable (decision 775).
    Arc,
    /// `Pin`: a `fix` struct (never moves after construction).
    Pin,
    /// `Atomic[Int]`: `forget`, not `copy`, portable; read and updated only through `&`.
    Atomic,
    Cap(CapK),
    /// A float local (`copy`, `forget`, portable).
    Flt(Fl),
    /// `FP { x: f64, y: f32 }`, a `copy` struct.
    FP,
    /// A vector local (`copy`, `forget`, portable).
    Vec(Shape),
    /// `VS { a: Simd[4] i32, b: Simd[16] u8, f: Simd[2] f64 }`, a `copy` struct.
    VS,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CapK {
    Throw,
    Park,
    LPark,
    Alloc,
    Free,
    Io,
    /// `main`'s executor `mv: Io` (or a helper's parameter passing it on): a `WorkStealing`
    /// installed around `main`'s body once code suspends on it (`Gen::mv_root`). A suspension
    /// on it moves every frame up to that `with`, the whole task, as an executor moves a parked
    /// strand (decision 13640); one on an `Io` a `with` binds moves only that `with`'s body.
    Mv,
    /// `Tasks`, a task executor (`TExec`): the task form of a nursery.
    Tasks,
    Panic,
    Signal,
    Process,
    /// `Fx.fx(x: Int) -> Int`, fallible: the handler may `abort`.
    Fx,
    /// `Rd`: tail ops with a borrow parameter, a borrow result and a `&mut` parameter.
    Rd,
    /// `Get.get() -> Int`, once: may be parked and resumed from `finally`.
    Get,
    /// `Hold.hold(x: &Int) -> Int`, once, with a borrow parameter.
    Hold,
    /// `Boom.boom(x: &Int) -> !`, raise, with a borrow parameter.
    Boom,
    /// `Fs.close(fd: Int)`: the capability `File`'s drop glue takes.
    Fs,
    /// Main's root `Threads` (`par`) and `Reactor` (the executor's `readable`).
    Threads,
    Reactor,
    Lock,
    /// `Sh { ping, get }`: a token of a `shared` handler that writes its state plainly or
    /// only atomically (R-SharedState).
    Sh,
}

impl Ty {
    fn copyable(self) -> bool {
        !matches!(
            self,
            Ty::S(false)
                | Ty::N
                | Ty::Home(_)
                | Ty::BoxN(_)
                | Ty::Owner(_)
                | Ty::Tok
                | Ty::Guard
                | Ty::Queue
                | Ty::Rc
                | Ty::Arc
                | Ty::Pin
                | Ty::Atomic
        )
    }

    fn observable(self) -> bool {
        !matches!(
            self,
            Ty::Owner(_) | Ty::FnStore | Ty::FnUnit | Ty::Queue | Ty::Cap(_)
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Dep {
    Var(usize),
    Reg(usize),
    Param(usize),
}

type Deps = BTreeSet<Dep>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum St {
    Live,
    Moved,
    Dead,
}

#[derive(Clone, Copy, Debug)]
enum Tgt {
    Var(usize),
    Param(usize),
}

/// What calling a closure or generated helper does to borrow origins.
#[derive(Clone, Default, Debug)]
struct Summary {
    ret: Deps,
    stores: Vec<(Tgt, Deps)>,
}

#[derive(Clone, Debug)]
struct Var {
    name: String,
    ty: Ty,
    st: St,
    deps: Deps,
    /// For `&mut` values: the local they point at.
    target: Option<usize>,
    sum: Option<Summary>,
    /// Never shadowed by a `let`: a recursive helper passes its parameters on by name, and
    /// hoists its `base` local above the recursion test.
    pinned: bool,
    /// A capability some statement performs an operation on (`p.park()`).
    performed: bool,
}

#[derive(Clone, Debug)]
struct Region {
    binder: Option<usize>,
    holder: Option<usize>,
    alive: bool,
    tracked: bool,
    active: u32,
}

/// A closure body or generated helper being generated: records captures and stores.
struct Frame {
    start: usize,
    is_fn: bool,
    params: Vec<usize>,
    caps: Deps,
    stores: Vec<(Tgt, Deps)>,
}

struct Val {
    code: String,
    deps: Deps,
    target: Option<usize>,
    /// Evaluating it makes a call, which may abort: `guarded` binds it with a guard for the
    /// live obligations. Kept by the expression builders; a statement's own `let_val` ignores it.
    calls: bool,
    /// A place (`x`, `x.r`, `*x`): `deref` may put `*` before it.
    place: bool,
}

impl Val {
    fn new(code: impl Into<String>, deps: Deps) -> Val {
        Val {
            code: code.into(),
            deps,
            target: None,
            calls: false,
            place: false,
        }
    }

    fn int(code: impl Into<String>) -> Val {
        Val::new(code, Deps::new())
    }

    /// Also makes a call when `calls` (it is one, or one of its operands makes one).
    fn calling(mut self, calls: bool) -> Val {
        self.calls |= calls;
        self
    }

    fn at_place(mut self) -> Val {
        self.place = true;
        self
    }

    /// A `&mut` value pointing at local `target`.
    fn pointing(mut self, target: Option<usize>) -> Val {
        self.target = target;
        self
    }
}

#[derive(Clone)]
struct Helper {
    name: String,
    caps: Vec<CapK>,
    params: Vec<Ty>,
    ret: Ty,
    sum: Summary,
    /// Takes a leading `n: Int` that bounds its self-recursion.
    rec: bool,
}

/// The type of a generated `const` item: a frozen type (systems.md §12.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KTy {
    Int,
    U8,
    U32,
    Usize,
    Bool,
    Str,
    /// `KS { a: u8, f: Bool }`, a `forget` struct.
    KS,
    /// `KE { KZero, KOne(u32) }`, a `forget` enum.
    KE,
    OptU8,
    /// `Array[n] u8`, `n` a literal or a `usize` `const`.
    Bytes,
    F32,
    F64,
    /// `FP`, a frozen struct of floats.
    FP,
    /// `Array[n] Int`, `n` a literal or a `usize` `const` (decision 8930).
    ArrInt,
    /// `Array[n] KS`, an array of frozen structs.
    ArrKS,
    /// A shared `&Slice u8`, a static view (decision 8931).
    View,
    /// `KV { name: &Slice u8, id: Int }`, a struct holding a view.
    KV,
}

/// A generated `const` item and what the generator knows of its value: an integer's, a
/// `Bool`'s (0 or 1), a `Str`'s, `Bytes`' or view's length (`KV`'s `name`'s), an array's
/// length, `KS`'s `a` (`flag` its `f`), `KE`'s payload (-1 for `KZero`).
#[derive(Clone, Debug)]
struct Const {
    name: String,
    ty: KTy,
    val: i128,
    flag: bool,
}

/// The effect a capability of kind `k` is typed with.
fn cap_effect(k: CapK) -> &'static str {
    match k {
        CapK::Throw => "Throw",
        CapK::Park => "Park",
        CapK::LPark => "LPark",
        CapK::Alloc => "Alloc",
        CapK::Free => "Free",
        CapK::Io | CapK::Mv => "Io",
        CapK::Tasks => "Tasks",
        CapK::Panic => "Panic",
        CapK::Signal => "Signal",
        CapK::Process => "Process",
        CapK::Fx => "Fx",
        CapK::Rd => "Rd",
        CapK::Get => "Get",
        CapK::Hold => "Hold",
        CapK::Boom => "Boom",
        CapK::Fs => "Fs",
        CapK::Threads => "Threads",
        CapK::Reactor => "Reactor",
        CapK::Lock => "Lock",
        CapK::Sh => "Sh",
    }
}

fn deps1(d: Dep) -> Deps {
    Deps::from([d])
}

fn render_block(stmts: &[String], tail: Option<&str>) -> String {
    if stmts.is_empty() && tail.is_none_or(|t| !t.contains('\n')) {
        return match tail {
            Some(t) => format!("{{ {t} }}"),
            None => "{ () }".to_string(),
        };
    }
    let mut s = String::from("{\n");
    for st in stmts.iter().map(String::as_str).chain(tail) {
        for line in st.lines() {
            s.push_str("    ");
            s.push_str(line);
            s.push('\n');
        }
    }
    s.push('}');
    s
}

/// `[a, b]`, or nothing for no items.
fn bracket(xs: &[String]) -> String {
    if xs.is_empty() {
        String::new()
    } else {
        format!("[{}]", xs.join(", "))
    }
}

// ---------------------------------------------------------------- shared declarations

/// The Pool-style executor of corpus.md §5.R A-exec-two-workers, `Workers<n>` with `n` worker
/// threads; `park` runs `$park` first (`migrate();` for `Workers1M`, whose clause moves only the
/// parked task's continuation: corpus.md §5.R A-exec-clause-migrate-moves-continuation).
macro_rules! workers {
    ($name:literal, $n:literal, $park:literal) => {
        concat!(
            "handler ",
            $name,
            "[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { ",
            $park,
            "slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..",
            $n,
            " {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}"
        )
    };
}

/// A shared declaration: key, keys it depends on, text.
type Decl = (&'static str, &'static [&'static str], &'static str);

/// Every declaration a program may need: key, keys it depends on, text. A program may declare
/// some it never uses, since handlers, drop glue and functions are checked once whether or not
/// anything reaches them (R-Bound).
#[rustfmt::skip]
const DECLS: &[Decl] = &[
    ("S", &[], "struct S: forget { r: &Int }"),
    ("SC", &[], "struct SC: forget copy { r: &Int }"),
    ("P", &[], "struct P: forget copy { x: Int }"),
    ("W", &["P"], "struct W: forget copy { p: P }"),
    ("N", &[], "struct N: forget { x: Int }"),
    ("L", &["N"], "struct L: forget { to: Ref[home] N }"),
    ("G", &[], "struct G: destruct { n: Int } drop { event(\"drop\") }"),
    ("Tok", &[], "#[on_abort = rollback]\nstruct Tok: linear { n: Int }\n\
                 fn finish(t: Tok) -> Unit { discard t }\n\
                 fn rollback(t: Tok) -> Unit { event(\"rollback\"); discard t }"),
    ("id", &[], "fn id(x: &Int) -> &Int { x }"),
    ("pick", &[], "fn pick(a: &Int, b: &Int) -> &Int { if *a < *b { a } else { b } }"),
    ("get", &[], "fn get(x: &Int) -> Int { *x }"),
    ("set", &["S"], "fn set(dst: &mut S, src: &Int) -> Unit { dst.r = src; }"),
    ("set_ref", &[], "fn set_ref(dst: &mut &Int, src: &Int) -> Unit { *dst = src; }"),
    ("store", &[], "fn store(dst: &mut Int, v: Int) -> Unit { *dst = v; }"),
    ("poke_ref", &["P"], "fn poke_ref<q: region>(r: Ref[q] P) -> Unit { r.x = 5 }"),
    ("poke_gen", &["P"], "fn poke_gen<q: region>[pa: Panic](g: Gen[q] P) -> Unit { let o = gen_set[pa](g, P { x: 5 }); () }"),
    ("get_r", &["S"], "fn get_r(s: &S) -> &Int { s.r }"),
    ("apply", &[], "fn apply(f: fn() -> Int) -> Int { f() }"),
    ("run_unit", &[], "fn run_unit(f: fn() -> Unit) -> Unit { f() }"),
    ("apply_ref", &[], "fn apply_ref(g: fn() -> &Int) -> &Int { g() }"),
    ("apply_arg", &[], "fn apply_arg(g: fn(&Int) -> Int, x: &Int) -> Int { g(x) }"),
    ("apply_store", &[], "fn apply_store(g: fn(&Int) -> Unit, x: &Int) -> Unit { g(x) }"),
    ("eat_arena", &[], "fn eat_arena(a: Arena) -> Unit { () }"),
    ("build", &["N"], "fn build[al: Alloc](v: Int) -> Box[_] N { new[al] N { x: v } }"),
    ("peek_home", &["L"], "fn peek_home(l: &L) -> Int { l.to.x }"),
    ("id_home", &["L"], "fn id_home(l: L) -> L { l }"),
    ("parse", &[], "fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw(\"neg\") } else { x } }"),
    ("throw_if", &[], "fn throw_if[t: Throw](x: Int) -> Unit { if x > 2 { t.throw(\"big\") } else { () } }"),
    ("consume_then", &["Tok", "throw_if"], "fn consume_then[t: Throw](tok: Tok, x: Int) -> Unit { finish(tok); throw_if[t](x) }"),
    ("run_cb", &[], "fn run_cb(g: fn() -> Unit) -> Unit { g() }"),
    ("run_cb_s", &[], "fn run_cb_s(g: fn() -> Unit within edges {S}) -> Unit { g() }"),
    ("tok_cb", &["Tok"], "fn tok_cb(g: fn() -> Unit) -> Unit { let tok = Tok { n: 0 }; g() on_abort tok; finish(tok) }"),
    ("tok_cb_raw", &["Tok"], "fn tok_cb_raw(g: fn() -> Unit) -> Unit { let tok = Tok { n: 0 }; g(); finish(tok) }"),
    ("call_c", &[], "extern \"C\" fn call_c(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }"),
    ("call_cu", &[], "extern \"C-unwind\" fn call_cu(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }"),
    ("Park", &[], "effect Park { once op park() -> Unit; }"),
    ("LPark", &[], "effect LPark { linear op lpark() -> Unit; }"),
    ("wait", &[], "fn wait[io: Io]() -> Unit { io.readable() }"),
    ("Hop", &[], "handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }"),
    ("rt_cb", &[], "fn rt_cb[a: Signal, p: Panic](x: Int) -> Int within realtime { if x > 7 { p.panic(\"oob\") } else { a.store(\"s\"); x } }"),
    // An allocator over storage of its own: its clause row is empty, so it is realtime-safe,
    // and its `alloc` is `tail`, so an arena or pool can sit over it. Its clauses write the
    // fields they borrow `&mut`, so both are `mut` (R-SharedState); `buf` is lent to its region
    // and named nowhere else (R-UnsafeScope clause 10).
    ("Fixed", &[], "handler Fixed(mut buf: Array[65536] u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }"),
    ("rt_alloc", &["N", "Fixed"], "fn rt_alloc[a: Signal](x: Int) -> Int within realtime { with al = Fixed(array_repeat(0u8, 65536), 0usize) { let s = arena[al](); let p = alloc_ref(s, N { x: x }); a.store(\"s\"); p.x } }"),
    ("park_twice", &["Park"], "fn park_twice[p: Park]() -> Unit { p.park(); p.park() }"),
    ("Pin", &[], "struct Pin: forget fix { n: Int }"),
    ("Fx", &[], "effect Fx { fallible op fx(x: Int) -> Int; }"),
    ("Rd", &[], "effect Rd { tail op rd(x: &Int) -> Int; tail op peek() -> &Int; tail op bump(x: &mut Int) -> Unit; }"),
    ("Get", &[], "effect Get { once op get() -> Int; }"),
    ("Hold", &[], "effect Hold { once op hold(x: &Int) -> Int; }"),
    ("Boom", &[], "effect Boom { raise op boom(x: &Int) -> !; }"),
    ("Fs", &[], "effect Fs { tail op close(fd: Int) -> Unit; }"),
    ("File", &["Fs"], "struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }"),
    ("FsLog", &["Fs"], "handler FsLog for Fs { tail close(fd: Int) { event(\"close\") } }"),
    ("HG", &[], "struct HG<T>: forget copy { g: Gen[home] T }"),
    ("rel", &[], "fn rel(t: Tracked) -> Unit { destroy t }"),
    ("rel_fs", &["Fs"], "fn rel_fs[fs: Fs](t: Tracked) -> Unit { destroy[fs] t }"),
    ("TH", &[], "struct TH: destruct { t: Tracked } drop { event(\"th\") }"),
    // §5.O hole shapes (holes.rs).
    ("WB", &["N"], "struct WB: forget { b: Box[home] N }"),
    ("WD", &["N"], "struct WD: destruct { b: Box[home] N } drop { event(\"wd\") }"),
    ("AF", &[], "struct AF: forget affine { v: Int }"),
    ("Napper", &["LPark"], "handler Napper for LPark { linear lpark() cont k { resume k(()) } }"),
    // Frames a non-tail `resume` keeps, for clauses that need one in Δ_inst (R-FrameAlloc). Its
    // clauses borrow its own storage `&mut`, so its receiver is exclusive (R-SharedState clause 8).
    ("FrameA", &[], "handler FrameA(mut buf: Array[65536] u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }"),
    ("Kick", &[], "effect Kick { tail op kick() -> Unit; }"),
    ("DK", &["Kick"], "struct DK: destruct {} drop[p: Kick] { event(\"glue\"); p.kick() }"),
    ("Die", &[], "effect Die { terminal op die() -> !; }"),
    ("FailK", &["Kick", "Die"], "handler FailK[p: Kick, pr: Process] for Die { terminal die() { p.kick(); pr.abort() } }"),
    ("Nop", &[], "effect Nop { tail op nop() -> Unit; }"),
    ("Leaf", &[], "struct Leaf: destruct { n: Int } drop { event(\"leaf\") }"),
    ("rdl", &["Leaf"], "fn rdl(x: Ref[_] Leaf) -> Unit { let v = x.n; event(\"rdl\") }"),
    ("Notify", &["rdl"], "struct Notify: destruct { target: Ref[home] Leaf } drop { rdl(self.target) }"),
    ("NotifyD", &["Leaf"], "struct NotifyD: destruct { target: Ref[home] Leaf } drop { let v = self.target.n; event(\"notify\") }"),
    ("GF", &[], "struct GF: destruct { x: Int } drop[f: Free] { () }"),
    ("AT", &[], "struct AT: destruct { t: Tracked[AT] } drop[f: Free] { () }"),
    ("BW", &[], "struct BW: destruct { v: Int, b: Buf<u8>[home] }"),
    ("wait_ref", &[], "fn wait_ref[io: Io](r: &Int) -> Int { io.readable(); *r }"),
    // Placed first (`need_first`): liveness numbers its loop from the program's first position.
    ("spin_ref", &[], "fn spin_ref[io: Io](r: &Int, n: Int) -> Int { loop { let v = *r; if n > 0 { return v } else { () }; io.readable(); n = n +% 1; } }"),
    ("swap_arena", &[], "fn swap_arena[al: Alloc](m: &mut Arena) -> Unit { *m = arena[al]() }"),
    // `peek` lends `k`, which no clause writes (R-HandOut clause 8, R-SharedState clause 8),
    // and `bump` writes `n`: a loan of `k` is still the instance's state, whose next operation
    // `HRl` refuses while it lives (R-Loan clause 16) and its `shared` twin `HRls` admits.
    ("Rl", &[], "effect Rl { tail op peek() -> &Int; tail op bump() -> Unit; }"),
    ("HRl", &["Rl"], "handler HRl(k: Int, mut n: Int) for Rl { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }"),
    ("HRls", &["Rl"], "handler HRls(k: Int, mut n: Int) for Rl shared { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }"),
    // Glue run where the destroyer sees it only at a type parameter (a generic function's or
    // handler's `T`) (holes.rs `unseen_glue`; decisions 2340, 2341); `DQg`'s glue neither
    // suspends nor migrates.
    ("DQg", &[], "struct DQg: destruct {} drop { event(\"dqg\") }"),
    ("Consume", &[], "effect Consume<X> { tail op consume(x: X) -> Unit; }"),
    ("DropIt", &["Consume"], "handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }"),
    // Glue a `terminal` clause runs at a type it cannot see: the answer type `R` a clause
    // destroys, a generic handler's `T` its `finally` destroys (holes.rs `terminal_unseen_glue`;
    // decision 2581); `DSpin`'s glue recurses forever.
    ("dspin", &[], "fn dspin() -> Unit { dspin() }"),
    ("DSpin", &["dspin"], "struct DSpin: destruct {} drop { dspin() }"),
    ("KeepG", &["Nop"], "handler KeepG<T>(x: T) for Nop { tail nop() { () } finally { let o = self.x; destroy o } }"),
    // A `dyn` box a `terminal` clause runs through a helper, whose divergence only the call
    // graph's `dyn`-call atom shows (holes.rs `terminal_unseen_dyn`; decision 2590).
    ("dcall", &[], "fn dcall(g: &Box[_] dyn fn() -> Unit) -> Unit { g() }"),
    ("dcall2", &["dcall"], "fn dcall2(g: &Box[_] dyn fn() -> Unit) -> Unit { dcall(g) }"),
    ("dkeep", &[], "fn dkeep(g: &Box[_] dyn fn() -> Unit) -> Unit { () }"),
    // Glue that suspends on a user `once` handler it installs, a scheduling point no executor
    // makes (holes.rs `unseen_glue`; decision 2420).
    ("PNow", &[], "effect PNow { once op pause() -> Unit; }"),
    ("Now1", &["PNow"], "handler Now1 for PNow { once pause() cont k { resume k(()) } }"),
    ("DNow", &["Now1"], "struct DNow: destruct {} drop { with w = Now1 { w.pause() } }"),
    // A clause that destroys the `with`'s value at its opaque answer type and halts (decision
    // 2421).
    ("PA", &[], "effect PA { linear op a() -> Unit; }"),
    ("Xe", &[], "effect Xe { tail op x() -> Unit; }"),
    ("DRl", &["Rl"], "struct DRl: destruct {} drop[e: Rl] { e.bump() }"),
    ("DXe", &["Xe"], "struct DXe: destruct {} drop[c: Xe] { c.x() }"),
    ("Bm", &[], "effect Bm { tail op bump() -> Unit; }"),
    ("DBm", &["Bm"], "struct DBm: destruct {} drop[c: Bm] { c.bump() }"),
    ("kick_bm", &["Bm"], "fn kick_bm[c: Bm]() -> Unit { c.bump() }"),
    ("Pb", &[], "effect Pb { once op park() -> Unit; tail op bump() -> Unit; }"),
    ("SQ", &[], "struct SQ: destruct { q: Queue[Unit, once], n: Int } drop { drop_empty(self.q) }"),
    ("mk_q", &[], "fn mk_q() -> Queue[Unit, once] { queue() }"),
    ("DQe", &[], "struct DQe: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }"),
    ("Ab", &[], "effect Ab { fallible op f() -> Unit; }"),
    ("boom_c", &[], "fn boom_c[t: Throw]() -> Unit { if coin() { t.throw(\"e\") } else { () } }"),
    ("Ei", &[], "effect Ei { tail op run() -> Unit; tail op ping() -> Unit; }"),
    // Glue suspending on the executor its destroyer supplies (`destroy[mv] d`, holes.rs
    // `migrate_glue`): `main`'s, so the destroyer's frames move with it. Shielded: glue may not
    // abort (R-DropRow).
    ("DM", &[], "struct DM: destruct {} drop[io: Io] { shield { io.readable() } }"),
    ("DMW", &["wait"], "struct DMW: destruct {} drop[io: Io] { shield { wait[io]() } }"),
    ("DML", &[], "struct DML: destruct {} drop { with io = LocalExecutor { io.readable() } }"),
    ("kill_dm", &["DM"], "fn kill_dm[io: Io](d: DM) -> Unit { destroy[io] d }"),
    ("Ep", &[], "effect Ep { tail op ping() -> Unit; }"),
    ("HEp", &["Ep"], "handler HEp(mut n: Int) for Ep { tail ping() { self.n = self.n +% 1 } }"),
    ("HEpS", &["Ep"], "handler HEpS(mut n: Int) for Ep shared { tail ping() { self.n = self.n +% 1 } }"),
    ("spin_c", &[], "extern \"C\" fn spin_c() -> ! { loop { } }"),
    ("TE", &["Fs"], "#[on_abort = undo_te]\nstruct TE: linear { n: Int }\n\
                    fn done_te(t: TE) -> Unit { discard t }\n\
                    fn undo_te[fs: Fs](t: TE) -> Unit { fs.close(1); discard t }"),
    // Shapes of the decisions 457, 458 and 460 holes (holes.rs `init_exit`, `glue_drops_bound`,
    // `state_place_write`).
    ("US", &["N"], "struct US: destruct { a: Box[heap] N, b: Int }"),
    // A bounded loop's state at its exit (holes.rs `init_for`).
    ("PF", &[], "struct PF: destruct { a: Int, b: Int }"),
    ("SF", &[], "struct SF: destruct { a: Int }\nfn take_sf(s: SF) -> Int { s.a }"),
    ("VoidF", &[], "enum VoidF: forget {}"),
    ("GE", &[], "struct GE: forget { hp: Int, atk: Int }"),
    ("Lv", &[], "struct Lv: forget copy invariant lvl <= 10u8 { lvl: u8, hits: u8 }\n\
                 fn lv_bump(l: Lv) -> Int { if add_proved(l.lvl, 245u8) > 250u8 { 1 } else { 0 } }"),
    ("Pk", &[], "effect Pk { tail op poke() -> Int; }"),
    ("bpeek", &[], "fn bpeek<r: region>(v: &Buf<Int>[r]) -> Int { if 50usize < v.len { buf_get<Int>(v, 50usize) } else { 0 } }"),
    ("speek", &[], "fn speek(s: &Slice Int) -> Int { if 50usize < s.len { slice_get<Int>(s, 50usize) } else { 0 } }"),
    // Element borrows across `&mut` calls on their `Buf` (holes.rs `elem_borrow_write`).
    ("EP", &[], "struct EP: forget { n: Int }"),
    ("ep_pop", &["EP"], "fn ep_pop<r: region>(v: &mut Buf<EP>[r]) -> Int { match buf_pop<EP>(v) { Some(e) => e.n, None => 0 } }"),
    ("ep_put", &["EP"], "fn ep_put<r: region>(v: &mut Buf<EP>[r], i: usize) -> Int { if i < v.len { let x = EP { n: 3 }; let o = buf_replace<EP>(v, i, x); o.n } else { 0 } }"),
    // Payload borrows into `Buf` elements across calls writing element storage (holes.rs
    // `elem_footprint_write`, decision 5345).
    ("ES", &[], "enum ES: forget { F(Int), E }"),
    ("es_clear", &["ES"], "fn es_clear<r: region>(v: &mut Buf<ES>[r], i: usize) -> Unit { if i < v.len { let o = buf_replace<ES>(v, i, E); () } else { () } }"),
    ("es_wrap", &["es_clear"], "fn es_wrap<r: region>(v: &mut Buf<ES>[r], i: usize) -> Unit { es_clear(v, i) }"),
    // Writes behind the `&mut` an `&mut` argument's referent holds (holes.rs `mut_behind_write`,
    // decisions 5375-5376).
    ("mb_set", &[], "fn mb_set(r: &mut &mut Box[_] Int, b: Box[_] Int) -> Box[_] Int { replace(&mut **r, b) }"),
    ("mb_swap", &[], "fn mb_swap(r: &mut &mut Box[_] Int, b: Box[_] Int) -> Box[_] Int { replace(*r, b) }"),
    ("mb_get", &[], "fn mb_get(r: &mut &mut Box[_] Int) -> &mut Box[_] Int { &mut **r }"),
    ("mb_peek", &[], "fn mb_peek(r: &mut &mut Box[_] Int) -> &Int { &***r }"),
    // Executor subset (holes.rs `exec_stmt`): shared handler tokens, a Pool-style executor.
    ("Sh", &[], "effect Sh { tail op ping() -> Unit; tail op get() -> Int; }"),
    ("ShL", &["Sh"], "effect ShL { tail op log() -> Unit; }"),
    ("Exec", &[], "effect Exec {\n    tail op waker() -> Waker;\n    once op park(w: Waker) -> Unit;\n    \
                  tail op wake(w: Waker) -> Unit;\n    once op readable(src: Int) -> Unit;\n    \
                  tail op spawn(f: held fn() -> Unit) -> Unit;\n}"),
    ("Workers1", &["Exec"], workers!("Workers1", "1", "")),
    ("Workers2", &["Exec"], workers!("Workers2", "2", "")),
    ("Workers1M", &["Exec"], workers!("Workers1M", "1", "migrate(); ")),
    // A task that suspends on its executor also performs an op of an outer `Mig` whose clause
    // suspends on `main`'s executor (decision 137's shape in the executor form: the move takes
    // the task's worker and the `par` drive below it); a helper that suspends on the executor
    // it is given (A-exec-body-helper-suspends).
    ("Mig", &[], "effect MigE { once op hop() -> Unit; }\n\
                 handler Mig[io: Io] for MigE shared { once hop() cont k { shield { io.readable() }; resume k(()) } }"),
    ("wait_ex", &["Exec"], "fn wait_ex[e: Exec]() -> Unit { e.readable(1) }"),
    // The task form of a nursery (decision 13270; holes.rs `texec`): the corpus ports' minimal
    // executor, whose body runs beside its tasks once it has performed `yield_now()`.
    ("Tasks", &[], "effect Tasks {\n    once op yield_now() -> Unit;\n    tail op spawn(f: held fn() -> Unit) -> Unit;\n}"),
    ("TExec", &["Tasks"], "handler TExec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {\n    \
                  once yield_now() cont k { slot_push_ready(self.s, k) }\n    \
                  tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }\n    \
                  finally {\n        par[th] i in 0..2 {\n            loop {\n                \
                  if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }\n            \
                  }\n        };\n        slot_drop(self.s)\n    }\n}"),
    ("Opt", &[], "enum Opt: forget copy { SomeI(Int), NoneI }"),
    ("OptG", &["G"], "enum OptG: destruct { SomeG(G), NoneG }"),
    ("OptTok", &["Tok"], "enum OptTok: linear { SomeTok(Tok), NoneTok }"),
    ("OptBox", &["N"], "enum OptBox: forget { SomeBox(Box[home] N), NoneBox(Int) }"),
    ("OptLink", &["N"], "enum OptLink: forget copy { SomeLink(Ref[home] N), NoneLink }"),
    ("CellOpt", &["Opt"], "struct CellOpt: forget copy { slot: Opt }"),
    ("clr_opt", &["Opt"], "fn clr_opt(q: &mut Opt) -> Unit { *q = NoneI }"),
    ("SOpt", &["Opt"], "struct SOpt: forget copy { e: Opt, k: Int }"),
    ("Wrap", &[], "struct Wrap<T: linear>: forget { v: T }"),
    ("Pair", &[], "struct Pair<A: copy, B: copy>: forget copy { a: A, b: B }"),
    ("GBox", &[], "struct GBox<T>: forget { b: Box[home] T }"),
    ("GW", &[], "struct GW<T: forget>: forget { v: T }"),
    ("Cell1", &[], "struct Cell1<T>: destruct { v: T }"),
    ("Ord", &[], "effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }"),
    ("IntOrd", &["Ord"], "handler IntOrd for Ord<Int> shared { tail cmp(a: &Int, b: &Int) { *a -% *b } }"),
    ("gen_id", &[], "fn gen_id<T: copy>(x: T) -> T { x }"),
    ("gen_kill", &["Fs"], "fn gen_kill<T: drops {fs}>[fs: Fs](x: T) -> Unit { destroy[fs] x }"),
    ("gen_ord", &["Ord"], "fn gen_ord<T>[o: Ord<T>](a: &T, b: &T) -> Int { o.cmp(a, b) }"),
    ("r_alloc", &["N"], "fn r_alloc<r: region>[a: Alloc[r]](v: Int) -> Box[r] N { new[a] N { x: v } }"),
    ("r_free", &["N"], "fn r_free<r: region>[f: Free[r]](b: Box[r] N) -> Int { let v = b.x; destroy b; v }"),
    ("heap_alloc", &["N"], "fn heap_alloc[a: Alloc[heap]](v: Int) -> Box[heap] N { new[a] N { x: v } }"),
    ("heap_free", &["N"], "fn heap_free[f: Free[heap]](b: Box[heap] N) -> Int { let v = b.x; destroy b; v }"),
    ("sig_first", &[], "fn sig_first(a: &Int, b: &Int) -> &{a} Int { a }"),
    // Native naming and `!` shapes (decisions 249–250): an instance and a struct named like
    // the instance's native name; a variant whose payload is `!`.
    ("One", &[], "struct One<A: copy>: forget copy { a: A }"),
    ("One_Int", &[], "struct One_Int: forget copy { a: Int, b: Int, c: Int }"),
    ("Dead", &[], "enum Dead: forget { Gone(!), Here(Int) }"),
    // An effect instance at a region-typed argument, instantiated by the `with` (decision 243)
    // and, through a capability parameter, by a call (decision 265), and a default naming an
    // earlier parameter (decision 244).
    ("RGet", &[], "effect RGet<T: forget> { tail op get() -> T; }"),
    ("HRGet", &["RGet", "N"], "handler HRGet<a: region>(k: Ref[a] N) for RGet<Ref[a] N> { tail get() { self.k } }"),
    ("rg_take", &["RGet", "N"], "fn rg_take<q: region>[g: RGet<Ref[q] N>]() -> Ref[q] N { g.get() }"),
    ("Pick", &[], "effect Pick<A: copy, B: copy = A> { tail op pick(x: A) -> B; }"),
    ("IntPick", &["Pick"], "handler IntPick for Pick<Int> { tail pick(x: Int) { x +% 1 } }"),
    ("gen_pick", &["Pick"], "fn gen_pick<T: copy>[p: Pick<T>](x: T) -> T { p.pick(x) }"),
    // Frozen types of `const` items (systems.md §12.3).
    ("KS", &[], "struct KS: forget { a: u8, f: Bool }"),
    ("KE", &[], "enum KE: forget { KZero, KOne(u32) }"),
    ("KV", &[], "struct KV: forget copy { name: &Slice u8, id: Int }"),
    // Floats (float.rs): a struct, an enum with float payloads, a generic effect at `f64` and
    // an effect with float op parameters and result.
    ("FP", &[], "struct FP: forget copy { x: f64, y: f32 }"),
    ("FE", &[], "enum FE: forget copy { FSome(f64), FPair(f32, Int), FNone }"),
    ("fp_len", &["FP"], "fn fp_len(p: &FP) -> f64 { fsqrt(fadd(fmul(p.x, p.x), from<f32, f64>(fmul(p.y, p.y)))) }"),
    ("fe_val", &["FE"], "fn fe_val(e: FE) -> f64 { match e { FSome(x) => x, FPair(y, n) => fadd(from<f32, f64>(y), nearest<Int, f64>(n)), FNone => 0.0 } }"),
    ("FOrd", &["Ord"], "handler FOrd for Ord<f64> shared { tail cmp(a: &f64, b: &f64) { if *a < *b { 0 -% 1 } else { if *a == *b { 0 } else { 1 } } } }"),
    ("Fm", &[], "effect Fm { tail op scale(x: f64, k: f32) -> f64; }"),
    ("FmH", &["Fm"], "handler FmH for Fm { tail scale(x: f64, k: f32) { fmul(x, from<f32, f64>(k)) } }"),
    // Vectors (simd.rs): a struct of vectors, an enum with vector payloads, an effect with a
    // vector op parameter and result.
    ("VS", &[], "struct VS: forget copy { a: Simd[4] i32, b: Simd[16] u8, f: Simd[2] f64 }"),
    ("VE", &[], "enum VE: forget copy { VInt(Simd[4] i32), VFl(Simd[4] f32), VNone }"),
    ("vs_sum", &["VS"], "fn vs_sum(p: &VS) -> Int { from<i32, Int>(simd_reduce_add(p.a)) +% from<u8, Int>(simd_reduce_max(p.b)) +% from<i8, Int>(sat<f64, i8>(simd_reduce_min(p.f))) }"),
    ("Vx", &[], "effect Vx { tail op mix(a: Simd[4] i32, k: i32) -> Simd[4] i32; }"),
    ("VxH", &["Vx"], "handler VxH for Vx { tail mix(a: Simd[4] i32, k: i32) { simd_select(simd_lt(a, simd_splat<Simd[4] i32>(k)), a, a +% simd_splat<Simd[4] i32>(k)) } }"),
    // Boxed closures (holes.rs `dyn_box`): called through `&`, `&mut`, and a `mut` box
    // through `&` (R-Dyn).
    ("dyn_shr", &[], "fn dyn_shr(c: &Box[_] dyn fn() -> Int) -> Int { c() }"),
    ("dyn_excl", &[], "fn dyn_excl(c: &mut Box[_] dyn mut fn() -> Int) -> Int { c() }"),
    ("dyn_shr_mut", &[], "fn dyn_shr_mut(c: &Box[_] dyn mut fn() -> Int) -> Int { c() }"),
];

fn decl(key: &str) -> &'static Decl {
    DECLS
        .iter()
        .find(|d| d.0 == key)
        .unwrap_or_else(|| panic!("unknown decl {key}"))
}

// ---------------------------------------------------------------- generator

const MAX_HELPERS: usize = 4;
/// Statement areas: borrow, closure, region, effect, copy, concurrency, realtime callbacks,
/// control and handler state (loops, user effects, handler fields, terminal, `fix`, `File`),
/// the shapes of the corpus.md §5.O soundness holes (`holes.rs`), the executor subset
/// (atomics, shared tokens crossing threads, `par`, executor tasks; `holes.rs`), enums and
/// integers, floats (`float.rs`), vectors (`simd.rs`) and over-aligned types (`align.rs`), and
/// `const` items (`holes.rs`).
const AREAS: usize = 12;
/// The areas' names, in `stmt`'s order, for the program's header comment.
const AREA_NAMES: [&str; AREAS] = [
    "borrow",
    "closure",
    "region",
    "effect",
    "copy",
    "concurrency",
    "realtime",
    "control/state",
    "holes",
    "executor",
    "enum/int/float/simd/align",
    "const",
];
/// `const` items a program declares before uses reuse them (dependencies may add more).
const MAX_CONSTS: usize = 8;
/// The arms of `effect_op`, in draw order (`Throw` has two draws).
const EFFECT_ARMS: [EffArm; 18] = [
    EffArm::Throw,
    EffArm::Throw,
    EffArm::ThrowIf,
    EffArm::Park,
    EffArm::LPark,
    EffArm::CallUnit,
    EffArm::Event,
    EffArm::Io,
    EffArm::Task,
    EffArm::Fail,
    EffArm::Fork,
    EffArm::Fx,
    EffArm::Rd,
    EffArm::Get,
    EffArm::Hold,
    EffArm::Boom,
    EffArm::Fs,
    EffArm::Shared,
];
/// `main`'s root capabilities: binder, kind, and whether `main` takes it only when an executor
/// production used it (`Gen::exec_root`).
const ROOT_CAPS: [(&str, CapK, bool); 9] = [
    ("alloc", CapK::Alloc, false),
    ("fr", CapK::Free, false),
    ("t", CapK::Throw, false),
    ("at", CapK::Signal, false),
    ("pn", CapK::Panic, false),
    ("pr", CapK::Process, false),
    ("rx", CapK::Reactor, true),
    ("th", CapK::Threads, true),
    ("lk", CapK::Lock, true),
];

struct Gen<S> {
    rng: S,
    sloppy: f64,
    area_w: [u32; AREAS],
    decl_keys: BTreeSet<&'static str>,
    decls: Vec<&'static Decl>,
    items: Vec<String>,
    fresh: usize,
    vars: Vec<Var>,
    regions: Vec<Region>,
    scopes: Vec<Vec<usize>>,
    floor: usize,
    frames: Vec<Frame>,
    no_move: u32,
    helpers: Vec<Helper>,
    in_helper: bool,
    /// Locals of a scope whose tail is being generated: borrowing them escapes.
    dying: BTreeSet<usize>,
    guard_floor: usize,
    flat_guards: bool,
    stmt_budget: u32,
    /// Locals with a smaller id were declared outside the innermost `loop` body: moving one
    /// would move it on every iteration.
    loop_floor: usize,
    loops: u32,
    /// `main` takes the root's `rx: Reactor, th: Threads` (an executor production used them).
    exec_root: bool,
    /// `main`'s body runs under `with mv = WorkStealing` (`CapK::Mv`): code suspended on `mv`
    /// or passed it on (`cap`).
    mv_root: bool,
    /// `main`'s bound, which the root's supply of its capabilities meets (`holes.rs`,
    /// `root_bounded_main`).
    main_bound: Option<&'static str>,
    /// The `const` items declared so far (`holes.rs`, `const_of`).
    consts: Vec<Const>,
    /// The families of over-aligned types declared so far (`align.rs`).
    asets: Vec<ASet>,
    /// Which `HOLES` wrote a statement (`hole_stmt`).
    holes: [bool; HOLES.len()],
    /// What each of those wrote: its statements and items, by index into `HOLES`.
    hole_text: Vec<(usize, String)>,
}

impl<S: Source> Gen<S> {
    fn new(mut rng: S) -> Gen<S> {
        let sloppy = rng.pick(&[0.0, 0.0, 0.03, 0.1, 0.3]);
        let mut area_w = [0u32; AREAS];
        for w in &mut area_w {
            *w = rng.pick(&[0, 1, 2, 3, 3]);
        }
        if area_w.iter().all(|&w| w == 0) {
            area_w[rng.below(AREAS)] = 3;
        }
        let flat_guards = rng.chance(0.15);
        Gen {
            rng,
            sloppy,
            area_w,
            decl_keys: BTreeSet::new(),
            decls: Vec::new(),
            items: Vec::new(),
            fresh: 0,
            vars: Vec::new(),
            regions: vec![Region {
                binder: None,
                holder: None,
                alive: true,
                tracked: false,
                active: 0,
            }],
            scopes: Vec::new(),
            floor: 0,
            frames: Vec::new(),
            no_move: 0,
            helpers: Vec::new(),
            in_helper: false,
            dying: BTreeSet::new(),
            guard_floor: 0,
            flat_guards,
            stmt_budget: 0,
            loop_floor: 0,
            loops: 0,
            exec_root: false,
            mv_root: false,
            main_bound: None,
            consts: Vec::new(),
            asets: Vec::new(),
            holes: [false; HOLES.len()],
            hole_text: Vec::new(),
        }
    }

    fn need(&mut self, key: &'static str) {
        if self.decl_keys.contains(key) {
            return;
        }
        let d = decl(key);
        for dep in d.1 {
            self.need(dep);
        }
        if self.decl_keys.insert(key) {
            self.decls.push(d);
        }
    }

    /// `need` for a declaration needing no other, placed before every other: the program's
    /// first function, whose code liveness numbers from the first position.
    fn need_first(&mut self, key: &'static str) {
        let d = decl(key);
        assert!(d.1.is_empty(), "{key} needs nothing");
        if self.decl_keys.insert(key) {
            self.decls.insert(0, d);
        }
    }

    fn fresh(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("{p}{}", self.fresh)
    }

    fn chance(&mut self, p: f64) -> bool {
        self.rng.chance(p)
    }

    // ------------------------------------------------------------ environment

    /// Whether local `id` is in `visible`: in scope and not shadowed by a later local.
    fn is_visible(&self, id: usize) -> bool {
        let name = &self.vars[id].name;
        let mut seen = false;
        for &j in self.scopes[self.floor..].iter().flatten() {
            if j == id {
                seen = true;
            } else if seen && self.vars[j].name == *name {
                return false;
            }
        }
        seen
    }

    fn visible(&self) -> Vec<usize> {
        let mut by_name: BTreeMap<&str, usize> = BTreeMap::new();
        for scope in &self.scopes[self.floor..] {
            for &id in scope {
                by_name.insert(&self.vars[id].name, id);
            }
        }
        let mut v: Vec<usize> = by_name.into_values().collect();
        v.sort_unstable();
        v
    }

    fn dep_alive(&self, d: &Dep) -> bool {
        match *d {
            Dep::Var(i) => self.vars[i].st == St::Live && !self.dying.contains(&i),
            Dep::Reg(r) => self.regions[r].alive,
            Dep::Param(_) => true,
        }
    }

    fn usable(&self, id: usize) -> bool {
        let v = &self.vars[id];
        v.st == St::Live
            && !self.dying.contains(&id)
            && v.deps.iter().all(|d| self.dep_alive(d))
            && v.target.is_none_or(|t| self.usable(t))
            && v.sum
                .as_ref()
                .is_none_or(|s| s.ret.iter().all(|d| self.dep_alive(d)))
            && match v.ty {
                Ty::RefN(r) | Ty::RefL(r) | Ty::RefG(r) | Ty::Home(r) | Ty::BoxN(r) => {
                    self.regions[r].alive
                }
                _ => true,
            }
    }

    /// Picks a visible live variable satisfying `pred`; with probability `sloppy` prefers one
    /// the model believes dangling.
    fn pick_var(&mut self, pred: impl Fn(&Self, usize) -> bool) -> Option<usize> {
        let mut good = Vec::new();
        let mut bad = Vec::new();
        for id in self.visible() {
            if self.vars[id].st != St::Live || !pred(self, id) {
                continue;
            }
            if self.usable(id) {
                good.push(id);
            } else {
                bad.push(id);
            }
        }
        if !bad.is_empty() && (good.is_empty() || self.rng.chance(self.sloppy)) {
            if good.is_empty() && !self.rng.chance(self.sloppy) {
                return None;
            }
            return Some(self.rng.pick(&bad));
        }
        if good.is_empty() {
            None
        } else {
            Some(self.rng.pick(&good))
        }
    }

    fn pick_ty(&mut self, want: Ty) -> Option<usize> {
        self.pick_var(|g, id| g.vars[id].ty == want)
    }

    fn movable(&self, id: usize) -> bool {
        id >= self.loop_floor
            && (self.no_move == 0 || self.frames.last().is_some_and(|f| id >= f.start))
    }

    fn declare(&mut self, name: String, ty: Ty, deps: Deps) -> usize {
        let id = self.vars.len();
        self.vars.push(Var {
            name,
            ty,
            st: St::Live,
            deps,
            target: None,
            sum: None,
            pinned: false,
            performed: false,
        });
        self.scopes.last_mut().expect("scope").push(id);
        id
    }

    /// A fresh name, or occasionally the name of a visible non-obligation local (shadowing).
    fn let_name(&mut self, p: &str) -> String {
        if self.chance(0.06) {
            let cands: Vec<usize> = self
                .visible()
                .into_iter()
                .filter(|&id| {
                    matches!(
                        self.vars[id].ty,
                        Ty::Int | Ty::Ref | Ty::P | Ty::S(_) | Ty::Owner(_)
                    ) && !matches!(self.vars[id].ty, Ty::Owner(r) if self.regions[r].tracked)
                        && !self.vars[id].pinned
                })
                .collect();
            if !cands.is_empty() {
                let id = self.rng.pick(&cands);
                return self.vars[id].name.clone();
            }
        }
        self.fresh(p)
    }

    /// Reads a variable, recording captures in enclosing closure frames.
    fn use_var(&mut self, id: usize) -> String {
        let deps = self.vars[id].deps.clone();
        let target = self.vars[id].target;
        for f in self.frames.iter_mut().rev() {
            if f.is_fn {
                break;
            }
            if id < f.start {
                f.caps.insert(Dep::Var(id));
                f.caps.extend(deps.iter().copied());
                if let Some(t) = target {
                    f.caps.insert(Dep::Var(t));
                }
            }
        }
        self.vars[id].name.clone()
    }

    fn move_var(&mut self, id: usize) -> String {
        let n = self.use_var(id);
        if !self.vars[id].ty.copyable() {
            self.vars[id].st = St::Moved;
            if let Ty::Owner(r) = self.vars[id].ty
                && self.regions[r].holder == Some(id)
            {
                self.regions[r].holder = None;
            }
        }
        n
    }

    /// Records that local `t` (or what param `t` points at) may now borrow from `deps`.
    fn store_into(&mut self, t: usize, deps: Deps, replace: bool) {
        let is_ptr = matches!(self.vars[t].ty, Ty::MutS(_) | Ty::MutRef);
        for f in self.frames.iter_mut().rev() {
            if f.is_fn {
                if is_ptr && let Some(j) = f.params.iter().position(|&p| p == t) {
                    f.stores.push((Tgt::Param(j), deps.clone()));
                    self.vars[t].deps.extend(deps);
                    return;
                }
                break;
            }
            if t < f.start {
                f.stores.push((Tgt::Var(t), deps));
                return;
            }
        }
        if replace {
            self.vars[t].deps = deps;
        } else {
            self.vars[t].deps.extend(deps);
        }
    }

    fn subst(d: &Deps, args: &[Val]) -> Deps {
        let mut out = Deps::new();
        for x in d {
            match *x {
                Dep::Param(j) if j < args.len() => out.extend(args[j].deps.iter().copied()),
                other => {
                    out.insert(other);
                }
            }
        }
        out
    }

    fn apply_summary(&mut self, sum: &Summary, args: &[Val]) -> Deps {
        for (tgt, deps) in &sum.stores {
            let deps = Self::subst(deps, args);
            match *tgt {
                Tgt::Var(t) => self.store_into(t, deps, false),
                Tgt::Param(j) => {
                    if let Some(t) = args.get(j).and_then(|a| a.target) {
                        self.store_into(t, deps, false);
                    }
                }
            }
        }
        Self::subst(&sum.ret, args)
    }

    fn holder_of(&self, r: usize) -> Option<usize> {
        let h = self.regions[r].holder?;
        self.is_visible(h).then_some(h)
    }

    /// A region whose owner is visible (or the heap, if `heap` and `alloc` is in scope).
    fn pick_region(&mut self, heap: bool, tracked_only: bool) -> Option<usize> {
        let mut good = Vec::new();
        let mut bad = Vec::new();
        for r in 1..self.regions.len() {
            if tracked_only && !self.regions[r].tracked {
                continue;
            }
            if let Some(h) = self.holder_of(r)
                && self.vars[h].st == St::Live
            {
                if self.regions[r].alive {
                    good.push(r);
                } else {
                    bad.push(r);
                }
            }
        }
        if heap && !tracked_only && self.cap(CapK::Alloc).is_some() {
            good.push(0);
        }
        if !bad.is_empty() && self.rng.chance(self.sloppy) {
            return Some(self.rng.pick(&bad));
        }
        if good.is_empty() {
            None
        } else {
            Some(self.rng.pick(&good))
        }
    }

    fn cap(&mut self, k: CapK) -> Option<String> {
        let id = self.cap_id(k)?;
        self.mv_root |= k == CapK::Mv && self.vars[id].name == "mv";
        Some(self.use_var(id))
    }

    /// A visible capability of kind `k`, unread.
    fn cap_id(&mut self, k: CapK) -> Option<usize> {
        self.pick_var(|g, id| g.vars[id].ty == Ty::Cap(k))
    }

    fn region_name(&self, r: usize) -> Option<String> {
        if r == 0 {
            return Some("_".into());
        }
        let b = self.regions[r].binder?;
        (self.vars[b].st == St::Live && self.is_visible(b)).then(|| self.vars[b].name.clone())
    }

    fn ty_str(&self, t: Ty) -> Option<String> {
        Some(match t {
            Ty::Int => "Int".into(),
            Ty::Ref => "&Int".into(),
            Ty::MutInt => "&mut Int".into(),
            Ty::MutRef => "&mut &Int".into(),
            Ty::MutS(c) => if c { "&mut SC" } else { "&mut S" }.into(),
            Ty::S(c) => if c { "SC" } else { "S" }.into(),
            Ty::P => "P".into(),
            Ty::W => "W".into(),
            Ty::N => "N".into(),
            Ty::RefN(r) => format!("Ref[{}] N", self.region_name(r)?),
            Ty::RefL(r) => format!("Ref[{}] L", self.region_name(r)?),
            Ty::RefG(r) => format!("Ref[{}] G", self.region_name(r)?),
            Ty::Home(r) => format!("L[{}]", self.region_name(r)?),
            Ty::BoxN(r) => format!("Box[{}] N", self.region_name(r)?),
            Ty::Owner(r) => if self.regions[r].tracked {
                "Tracked"
            } else {
                "Arena"
            }
            .into(),
            Ty::FnInt => "fn() -> Int".into(),
            Ty::FnRef => "fn() -> &Int".into(),
            Ty::FnArg => "fn(&Int) -> Int".into(),
            Ty::FnStore => "fn(&Int) -> Unit".into(),
            Ty::FnUnit => "fn() -> Unit".into(),
            Ty::Tok => "Tok".into(),
            Ty::Guard => "G".into(),
            Ty::Queue => "Queue[Unit, once]".into(),
            Ty::Rc => "Rc[_] Int".into(),
            Ty::Arc => "Arc[_] Int".into(),
            Ty::Pin => "Pin".into(),
            Ty::Atomic => "Atomic[Int]".into(),
            Ty::Flt(f) => f.name().into(),
            Ty::FP => "FP".into(),
            Ty::Vec(s) => s.to_string(),
            Ty::VS => "VS".into(),
            Ty::Cap(_) => return None,
        })
    }

    fn consume_code(&self, id: usize) -> Option<String> {
        let n = &self.vars[id].name;
        Some(match self.vars[id].ty {
            Ty::BoxN(_) | Ty::Guard | Ty::Rc | Ty::Arc => format!("destroy {n};"),
            Ty::Owner(r) if self.regions[r].tracked => format!("destroy {n};"),
            Ty::Tok => format!("finish({n});"),
            Ty::Queue => format!("drop_empty({n});"),
            _ => return None,
        })
    }

    /// Live obligations a guard here must consume. Values declared outside the innermost
    /// `with` body are left to the guard on that `with` (unless this program uses flat guards,
    /// which over-consume on purpose).
    fn obligations(&self) -> Vec<usize> {
        if self.no_move > 0 {
            return Vec::new();
        }
        self.visible()
            .into_iter()
            .filter(|&id| {
                self.vars[id].st == St::Live
                    && self.consume_code(id).is_some()
                    && (self.flat_guards || id >= self.guard_floor)
            })
            .collect()
    }

    /// Starts a `with` body: guards inside it consume only what it declares. Returns the old
    /// floor to restore.
    fn enter_guard_scope(&mut self) -> usize {
        std::mem::replace(&mut self.guard_floor, self.vars.len())
    }

    fn kill_region_if_held(&mut self, id: usize) {
        if let Ty::Owner(r) = self.vars[id].ty
            && self.regions[r].holder == Some(id)
        {
            self.regions[r].alive = false;
            self.regions[r].holder = None;
        }
    }

    fn consume(&mut self, id: usize) -> String {
        let code = self.consume_code(id).expect("obligation");
        self.use_var(id);
        self.kill_region_if_held(id);
        self.vars[id].st = St::Moved;
        code
    }

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    /// Ends the innermost scope: consumes live obligations (latest first) and kills locals.
    fn close_scope(&mut self, out: &mut Vec<String>) {
        self.consume_scope(out);
        for id in self.scopes.pop().unwrap_or_default() {
            self.kill_region_if_held(id);
            self.vars[id].st = St::Dead;
        }
    }

    /// Consumes the innermost scope's live obligations, latest first.
    fn consume_scope(&mut self, out: &mut Vec<String>) {
        let n = self.scopes.last().map_or(0, Vec::len);
        for i in (0..n).rev() {
            let id = self.scopes.last().expect("scope")[i];
            if self.vars[id].st == St::Live && self.consume_code(id).is_some() {
                let c = self.consume(id);
                out.push(c);
            }
        }
    }

    fn snapshot(&self) -> (Vec<Var>, Vec<Region>) {
        (self.vars.clone(), self.regions.clone())
    }

    /// Restores the state of everything that existed at `snap`; later locals and regions (from
    /// the other branch) stay allocated, dead, so ids remain unique.
    fn restore(&mut self, snap: (Vec<Var>, Vec<Region>)) {
        let (vs, rs) = snap;
        for (id, v) in vs.into_iter().enumerate() {
            self.vars[id] = v;
        }
        for (r, x) in rs.into_iter().enumerate() {
            self.regions[r] = x;
        }
    }

    /// Joins the state after the `then` branch (`a`) with the current (`else`) state; returns
    /// extra consumption code for the `then` and `else` branches so both consume the same set.
    fn join(&mut self, a: (Vec<Var>, Vec<Region>), base: usize) -> (Vec<String>, Vec<String>) {
        let (va, ra) = a;
        let (mut extra_a, mut extra_b) = (Vec::new(), Vec::new());
        for id in 0..self.vars.len() {
            if id >= base {
                self.vars[id].st = St::Dead;
                continue;
            }
            let (sa, sb) = (va[id].st, self.vars[id].st);
            if sa != sb {
                if sa == St::Live
                    && sb != St::Live
                    && let Some(c) = self.consume_code(id)
                {
                    extra_a.push(c);
                } else if sb == St::Live
                    && sa != St::Live
                    && let Some(c) = self.consume_code(id)
                {
                    extra_b.push(c);
                    self.kill_region_if_held(id);
                }
                self.vars[id].st = if sa == St::Dead || sb == St::Dead {
                    St::Dead
                } else {
                    St::Moved
                };
            }
            let da = va[id].deps.clone();
            self.vars[id].deps.extend(da);
        }
        for r in 0..self.regions.len() {
            if r < ra.len() {
                self.regions[r].alive &= ra[r].alive;
                if ra[r].holder != self.regions[r].holder {
                    self.regions[r].holder = None;
                }
            } else {
                self.regions[r].alive = false;
            }
        }
        (extra_a, extra_b)
    }

    // ------------------------------------------------------------ expressions

    fn lit(&mut self) -> Val {
        Val::int(self.rng.pick(&["0", "1", "2", "3", "5", "7"]))
    }

    /// An `Int` read of a variable of any observable type.
    fn read(&mut self, id: usize) -> Val {
        let ty = self.vars[id].ty;
        let n = self.use_var(id);
        let mut calls = false;
        let code = match ty {
            Ty::Int => n,
            Ty::Ref | Ty::MutInt => format!("*{n}"),
            Ty::MutRef => format!("**{n}"),
            Ty::MutS(_) | Ty::S(_) => format!("*{n}.r"),
            Ty::P | Ty::N | Ty::RefN(_) | Ty::BoxN(_) => format!("{n}.x"),
            Ty::W => format!("{n}.p.x"),
            Ty::RefL(_) | Ty::Home(_) => format!("{n}.to.x"),
            Ty::RefG(_) | Ty::Tok | Ty::Guard | Ty::Pin => format!("{n}.n"),
            Ty::FnInt | Ty::FnRef => {
                let sum = self.vars[id].sum.clone().unwrap_or_default();
                self.apply_summary(&sum, &[]);
                calls = true;
                if ty == Ty::FnInt {
                    format!("{n}()")
                } else {
                    self.need("get");
                    format!("get({n}())")
                }
            }
            Ty::FnArg => {
                let a = self.reference(0);
                let sum = self.vars[id].sum.clone().unwrap_or_default();
                self.apply_summary(&sum, std::slice::from_ref(&a));
                calls = true;
                format!("{n}({})", a.code)
            }
            Ty::Rc | Ty::Arc => format!("*{n}"),
            Ty::Atomic => {
                calls = true;
                format!("atomic_load(&{n}, SeqCst)")
            }
            Ty::Flt(f) => format!("from<i8, Int>(sat<{f}, i8>({n}))"),
            Ty::FP => format!("from<i16, Int>(sat<f32, i16>({n}.y))"),
            Ty::Vec(s) => self.vec_read(s, &n),
            Ty::VS => format!("from<i8, Int>(sat<i32, i8>(simd_lane({n}.a, 0usize)))"),
            _ => unreachable!("not observable"),
        };
        Val::int(code).calling(calls)
    }

    fn observe(&mut self) -> Option<Val> {
        let id = self.pick_var(|g, id| g.vars[id].ty.observable())?;
        Some(self.read(id))
    }

    /// `*e` when `e` is a place, else `get(e)` (only places can be dereferenced).
    fn deref(&mut self, v: Val) -> Val {
        if v.place {
            Val::int(format!("*{}", v.code))
        } else {
            self.need("get");
            Val::int(format!("get({})", v.code)).calling(true)
        }
    }

    /// A small `Int` with no braces, safe in `if` conditions.
    fn simple_int(&mut self) -> Val {
        if self.chance(0.5)
            && let Some(id) = self.pick_ty(Ty::Int)
        {
            return Val::int(self.use_var(id));
        }
        self.lit()
    }

    fn cond(&mut self) -> Val {
        match self.rng.below(10) {
            0 => Val::int("true"),
            1 => Val::int("false"),
            // Both branches run, each on its own explored path.
            2 | 3 => Val::int("coin()").calling(true),
            8 => self.float_bool(0),
            9 => {
                // Both operands evaluated, one kept (decision 3884).
                let a = self.simple_int();
                let b = self.simple_int();
                let (c, e) = (self.chance(0.5), self.chance(0.5));
                Val::int(format!(
                    "select_unpredictable({} < {}, {c}, {e})",
                    a.code, b.code
                ))
            }
            _ => {
                let a = self.simple_int();
                let b = self.simple_int();
                let op = self.rng.pick(&["<", "==", ">=", "<="]);
                Val::int(format!("{} {op} {}", a.code, b.code))
            }
        }
    }

    fn int(&mut self, d: u32) -> Val {
        let n = if d == 0 { 3 } else { 23 };
        for _ in 0..4 {
            let choice = self.rng.below(n);
            if let Some(v) = self.int_alt(d, choice) {
                return v;
            }
        }
        self.lit()
    }

    fn int_alt(&mut self, d: u32, choice: usize) -> Option<Val> {
        match choice {
            0 => Some(self.lit()),
            1 | 2 => self.observe(),
            3 => {
                let a = self.reference(d.saturating_sub(1));
                Some(self.deref(a))
            }
            4 => {
                self.need("get");
                let a = self.reference(d - 1);
                Some(Val::int(format!("get({})", a.code)).calling(true))
            }
            5 | 6 => {
                let a = self.int(d - 1);
                let b = self.int(d - 1);
                let op = self.rng.pick(&["+%", "-%"]);
                Some(Val::int(format!("{} {op} {}", a.code, b.code)).calling(a.calls || b.calls))
            }
            7 => {
                let c = self.cond();
                let a = self.int(d - 1);
                let b = self.int(d - 1);
                Some(
                    Val::int(format!(
                        "if {} {{ {} }} else {{ {} }}",
                        c.code, a.code, b.code
                    ))
                    .calling(c.calls || a.calls || b.calls),
                )
            }
            8 => {
                self.need("apply");
                let f = self.fn_value(Ty::FnInt, d - 1)?;
                let sum = f.1.clone();
                self.apply_summary(&sum, &[]);
                Some(Val::int(format!("apply({})", f.0.code)).calling(true))
            }
            9 => {
                self.need("apply_arg");
                let f = self.fn_value(Ty::FnArg, d - 1)?;
                let a = self.reference(d - 1);
                let sum = f.1.clone();
                self.apply_summary(&sum, std::slice::from_ref(&a));
                Some(Val::int(format!("apply_arg({}, {})", f.0.code, a.code)).calling(true))
            }
            10 => self.helper_call(Ty::Int, d - 1),
            11 => {
                let id = self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::Home(_)))?;
                self.need("peek_home");
                Some(Val::int(format!("peek_home(&{})", self.use_var(id))).calling(true))
            }
            12 => {
                let c = self.cap(CapK::Throw)?;
                self.need("parse");
                let a = self.int(d - 1);
                Some(Val::int(format!("parse[{c}]({})", a.code)).calling(true))
            }
            14 => {
                let c = self.cap(CapK::Fx)?;
                let a = self.int(d - 1);
                Some(Val::int(format!("{c}.fx({})", a.code)).calling(true))
            }
            15 => {
                let c = self.cap(CapK::Rd)?;
                let a = self.reference(d - 1);
                Some(Val::int(format!("{c}.rd({})", a.code)).calling(true))
            }
            16 => {
                let c = self.cap(CapK::Get)?;
                Some(Val::int(format!("{c}.get()")).calling(true))
            }
            17 => {
                let c = self.cap(CapK::Hold)?;
                let a = self.reference(d - 1);
                Some(Val::int(format!("{c}.hold({})", a.code)).calling(true))
            }
            18 => Some(self.const_int()),
            13 => {
                let ext = self.rng.pick(&["call_c", "call_cu"]);
                self.need(ext);
                let a = self.simple_int();
                let (cb, sum) = self.closure_lit(ClosK::IntInt, d - 1);
                self.apply_summary(&sum, &[]);
                Some(Val::int(format!("{ext}({}, {})", a.code, cb.code)).calling(true))
            }
            19 => Some(self.float_int(d)),
            20 => Some(self.vec_int(d)),
            21 => {
                // Both operands evaluated, one kept (decision 3884).
                let c = self.cond();
                let a = self.int(d - 1);
                let b = self.int(d - 1);
                Some(
                    Val::int(format!(
                        "select_unpredictable({}, {}, {})",
                        c.code, a.code, b.code
                    ))
                    .calling(c.calls || a.calls || b.calls),
                )
            }
            22 => Some(self.bits_int(d)),
            _ => unreachable!("int draws below 23"),
        }
    }

    fn reference(&mut self, d: u32) -> Val {
        let n = if d == 0 { 8 } else { 18 };
        for _ in 0..6 {
            let choice = self.rng.below(n);
            if let Some(v) = self.ref_alt(d, choice) {
                return v;
            }
        }
        // Fallback: borrow any visible `Int`.
        let x = self.pick_ty(Ty::Int).unwrap_or_else(|| {
            let vis = self.visible();
            *vis.iter()
                .find(|&&id| self.vars[id].ty == Ty::Int && self.vars[id].st == St::Live)
                .expect("an Int local in scope")
        });
        let name = self.use_var(x);
        Val::new(format!("&{name}"), deps1(Dep::Var(x)))
    }

    fn ref_alt(&mut self, d: u32, choice: usize) -> Option<Val> {
        match choice {
            0 | 1 => self.pick_ty(Ty::Int).map(|x| {
                let name = self.use_var(x);
                Val::new(format!("&{name}"), deps1(Dep::Var(x)))
            }),
            2 => self
                .pick_var(|g, id| matches!(g.vars[id].ty, Ty::P | Ty::N | Ty::W | Ty::Pin))
                .map(|x| {
                    let name = self.use_var(x);
                    let mut deps = self.vars[x].deps.clone();
                    deps.insert(Dep::Var(x));
                    let f = match self.vars[x].ty {
                        Ty::W => "p.x",
                        Ty::Pin => "n",
                        _ => "x",
                    };
                    Val::new(format!("&{name}.{f}"), deps)
                }),
            3 | 4 => self.pick_ty(Ty::Ref).map(|x| {
                let deps = self.vars[x].deps.clone();
                Val::new(self.use_var(x), deps).at_place()
            }),
            5 => self
                .pick_var(|g, id| matches!(g.vars[id].ty, Ty::S(_) | Ty::MutS(_)))
                .map(|x| {
                    let src = self.vars[x].target.unwrap_or(x);
                    let deps = self.vars[src].deps.clone();
                    Val::new(format!("{}.r", self.use_var(x)), deps).at_place()
                }),
            6 => self.pick_ty(Ty::MutRef).map(|x| {
                let src = self.vars[x].target.unwrap_or(x);
                let deps = self.vars[src].deps.clone();
                Val::new(format!("*{}", self.use_var(x)), deps).at_place()
            }),
            7 => self.pick_ty(Ty::FnRef).map(|x| {
                let sum = self.vars[x].sum.clone().unwrap_or_default();
                let mut deps = self.apply_summary(&sum, &[]);
                deps.extend(self.vars[x].deps.iter().copied());
                Val::new(format!("{}()", self.use_var(x)), deps).calling(true)
            }),
            8 => {
                self.need("id");
                let a = self.reference(d - 1);
                Some(Val::new(format!("id({})", a.code), a.deps).calling(true))
            }
            9 => {
                self.need("pick");
                let a = self.reference(d - 1);
                let b = self.reference(d - 1);
                let mut deps = a.deps;
                deps.extend(b.deps);
                Some(Val::new(format!("pick({}, {})", a.code, b.code), deps).calling(true))
            }
            10 => self.pick_ty(Ty::S(false)).map(|x| {
                self.need("get_r");
                let mut deps = self.vars[x].deps.clone();
                deps.insert(Dep::Var(x));
                Val::new(format!("get_r(&{})", self.use_var(x)), deps).calling(true)
            }),
            11 => {
                if !self.chance(0.08) {
                    return None;
                }
                self.need("apply_ref");
                let f = self.fn_value(Ty::FnRef, d - 1)?;
                let mut deps = self.apply_summary(&f.1, &[]);
                deps.extend(f.0.deps);
                Some(Val::new(format!("apply_ref({})", f.0.code), deps).calling(true))
            }
            12 => {
                let c = self.cond();
                let a = self.reference(d - 1);
                let b = self.reference(d - 1);
                let calls = c.calls || a.calls || b.calls;
                let mut deps = a.deps;
                deps.extend(b.deps);
                Some(
                    Val::new(
                        format!("if {} {{ {} }} else {{ {} }}", c.code, a.code, b.code),
                        deps,
                    )
                    .calling(calls),
                )
            }
            13 => self
                .pick_var(|g, id| matches!(g.vars[id].ty, Ty::RefN(_) | Ty::BoxN(_) | Ty::Home(_)))
                .map(|x| {
                    let mut deps = self.vars[x].deps.clone();
                    deps.insert(Dep::Var(x));
                    let f = if matches!(self.vars[x].ty, Ty::Home(_)) {
                        "to.x"
                    } else {
                        "x"
                    };
                    Val::new(format!("&{}.{f}", self.use_var(x)), deps)
                }),
            16 => {
                // The result borrows the handler's state: never outlives the capability.
                let id = self.pick_var(|g, id| g.vars[id].ty == Ty::Cap(CapK::Rd))?;
                let mut deps = self.vars[id].deps.clone();
                deps.insert(Dep::Var(id));
                Some(Val::new(format!("{}.peek()", self.use_var(id)), deps).calling(true))
            }
            17 => {
                // A field read out of a temporary borrows what the temporary did.
                self.need("S");
                let a = self.reference(d - 1);
                Some(Val::new(format!("S {{ r: {} }}.r", a.code), a.deps).calling(a.calls))
            }
            14 | 15 => self.helper_call(Ty::Ref, d - 1),
            _ => unreachable!("reference draws below 18"),
        }
    }

    /// A function value: an existing variable or a closure literal.
    fn fn_value(&mut self, ty: Ty, d: u32) -> Option<(Val, Summary)> {
        self.fn_value_kind(ty, d).map(|(v, sum, _)| (v, sum))
    }

    /// `fn_value`, and whether the value is a closure literal (not a variable).
    fn fn_value_kind(&mut self, ty: Ty, d: u32) -> Option<(Val, Summary, bool)> {
        if self.chance(0.5)
            && let Some(id) = self.pick_ty(ty)
        {
            let mut deps = self.vars[id].deps.clone();
            let sum = self.vars[id].sum.clone().unwrap_or_default();
            deps.extend(
                sum.ret
                    .iter()
                    .filter(|d| !matches!(d, Dep::Param(_)))
                    .copied(),
            );
            return Some((Val::new(self.use_var(id), deps), sum, false));
        }
        let (v, sum) = self.closure_lit(ClosK::of(ty)?, d);
        Some((v, sum, true))
    }

    /// Generates a value of `ty` (`None` if nothing of that type can be built here).
    fn expr(&mut self, ty: Ty, d: u32) -> Option<Val> {
        self.rng.span_start(SPAN_EXPR);
        let v = self.expr_inner(ty, d);
        self.rng.span_end();
        v
    }

    fn expr_inner(&mut self, ty: Ty, d: u32) -> Option<Val> {
        match ty {
            Ty::Int => Some(self.int(d)),
            Ty::Ref => Some(self.reference(d)),
            Ty::MutInt => {
                let (src, field) = if self.chance(0.7) {
                    (Ty::Int, "")
                } else {
                    (Ty::P, ".x")
                };
                let x = self.pick_ty(src)?;
                Some(
                    Val::new(
                        format!("&mut {}{field}", self.use_var(x)),
                        deps1(Dep::Var(x)),
                    )
                    .pointing(Some(x)),
                )
            }
            Ty::MutRef => {
                let x = self.pick_ty(Ty::Ref)?;
                let mut deps = self.vars[x].deps.clone();
                deps.insert(Dep::Var(x));
                Some(Val::new(format!("&mut {}", self.use_var(x)), deps).pointing(Some(x)))
            }
            Ty::MutS(c) => {
                if self.chance(0.3)
                    && let Some(x) = self.pick_ty(Ty::MutS(c))
                {
                    let deps = self.vars[x].deps.clone();
                    let target = self.vars[x].target.or(Some(x));
                    return Some(Val::new(self.use_var(x), deps).pointing(target));
                }
                let x = self.pick_ty(Ty::S(c))?;
                let mut deps = self.vars[x].deps.clone();
                deps.insert(Dep::Var(x));
                Some(Val::new(format!("&mut {}", self.use_var(x)), deps).pointing(Some(x)))
            }
            Ty::S(c) => {
                self.need(if c { "SC" } else { "S" });
                if self.chance(0.4)
                    && let Some(x) = self.pick_var(|g, id| g.vars[id].ty == ty && g.movable(id))
                {
                    let deps = self.vars[x].deps.clone();
                    return Some(Val::new(self.move_var(x), deps));
                }
                let r = self.reference(d.saturating_sub(1));
                let name = if c { "SC" } else { "S" };
                Some(Val::new(format!("{name} {{ r: {} }}", r.code), r.deps).calling(r.calls))
            }
            Ty::P => {
                self.need("P");
                if self.chance(0.4)
                    && let Some(x) = self.pick_ty(Ty::P)
                {
                    return Some(Val::int(self.use_var(x)));
                }
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("P {{ x: {} }}", v.code)).calling(v.calls))
            }
            Ty::W => {
                self.need("W");
                if self.chance(0.4)
                    && let Some(x) = self.pick_ty(Ty::W)
                {
                    return Some(Val::int(self.use_var(x)));
                }
                let p = self.expr(Ty::P, d.saturating_sub(1))?;
                Some(Val::int(format!("W {{ p: {} }}", p.code)).calling(p.calls))
            }
            Ty::N => {
                self.need("N");
                if self.chance(0.3)
                    && let Some(x) = self.pick_var(|g, id| g.vars[id].ty == Ty::N && g.movable(id))
                {
                    return Some(Val::int(self.move_var(x)));
                }
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("N {{ x: {} }}", v.code)).calling(v.calls))
            }
            Ty::RefN(r) | Ty::RefG(r) => {
                if self.chance(0.3)
                    && let Some(x) = self.pick_ty(ty)
                {
                    let deps = self.vars[x].deps.clone();
                    return Some(Val::new(self.use_var(x), deps));
                }
                let h = self.holder_of(r)?;
                let owner = self.use_var(h);
                let v = self.int(d.saturating_sub(1));
                let lit = if matches!(ty, Ty::RefG(_)) {
                    self.need("G");
                    format!("G {{ n: {} }}", v.code)
                } else {
                    self.need("N");
                    format!("N {{ x: {} }}", v.code)
                };
                Some(
                    Val::new(format!("alloc_ref({owner}, {lit})"), deps1(Dep::Reg(r)))
                        .calling(true),
                )
            }
            Ty::Home(r) => {
                self.need("L");
                if self.chance(0.3)
                    && let Some(x) = self.pick_var(|g, id| g.vars[id].ty == ty && g.movable(id))
                {
                    let deps = self.vars[x].deps.clone();
                    let n = self.move_var(x);
                    if self.chance(0.3) {
                        self.need("id_home");
                        return Some(Val::new(format!("id_home({n})"), deps).calling(true));
                    }
                    return Some(Val::new(n, deps));
                }
                let src = self.home_src(r);
                let to = self.expr(Ty::RefN(src), d.saturating_sub(1))?;
                let calls = to.calls;
                let mut deps = to.deps;
                deps.insert(Dep::Reg(r));
                Some(Val::new(format!("L {{ to: {} }}", to.code), deps).calling(calls))
            }
            Ty::RefL(r) => {
                self.need("L");
                if self.chance(0.3)
                    && let Some(x) = self.pick_ty(ty)
                {
                    let deps = self.vars[x].deps.clone();
                    return Some(Val::new(self.use_var(x), deps));
                }
                let h = self.holder_of(r)?;
                let owner = self.use_var(h);
                let src = self.home_src(r);
                let to = self.expr(Ty::RefN(src), d.saturating_sub(1))?;
                let mut deps = to.deps;
                deps.insert(Dep::Reg(r));
                Some(
                    Val::new(format!("alloc_ref({owner}, L {{ to: {} }})", to.code), deps)
                        .calling(true),
                )
            }
            Ty::BoxN(r) => {
                self.need("N");
                if self.chance(0.25)
                    && let Some(x) = self.pick_var(|g, id| g.vars[id].ty == ty && g.movable(id))
                {
                    let deps = self.vars[x].deps.clone();
                    return Some(Val::new(self.move_var(x), deps));
                }
                let v = self.int(d.saturating_sub(1));
                let (cap, activate) = if r == 0 {
                    (self.cap(CapK::Alloc)?, None)
                } else {
                    let h = self.holder_of(r)?;
                    let n = self.use_var(h);
                    let active = self.regions[r].active > 0;
                    (
                        format!("{n}.alloc"),
                        (!active || self.chance(0.2)).then_some(n),
                    )
                };
                let (body, calls) = if self.chance(0.3) {
                    self.need("build");
                    (format!("build[{cap}]({})", v.code), true)
                } else {
                    (format!("new[{cap}] N {{ x: {} }}", v.code), v.calls)
                };
                let code = match activate {
                    Some(n) => format!("with {n} {{ {body} }}"),
                    None => body,
                };
                Some(Val::new(code, deps1(Dep::Reg(r))).calling(calls))
            }
            Ty::FnInt | Ty::FnRef | Ty::FnArg | Ty::FnStore | Ty::FnUnit => {
                let (v, _) = self.fn_value(ty, d)?;
                Some(v)
            }
            Ty::Tok => {
                self.need("Tok");
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("Tok {{ n: {} }}", v.code)).calling(v.calls))
            }
            Ty::Guard => {
                self.need("G");
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("G {{ n: {} }}", v.code)).calling(v.calls))
            }
            Ty::Queue => Some(Val::int("queue()").calling(true)),
            Ty::Rc => {
                if self.chance(0.3)
                    && let Some(x) = self.pick_var(|g, id| g.vars[id].ty == Ty::Rc && g.movable(id))
                {
                    return Some(Val::int(self.move_var(x)));
                }
                let cap = self.cap(CapK::Alloc)?;
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("rc[{cap}]({})", v.code)).calling(true))
            }
            Ty::Arc => {
                if self.chance(0.3)
                    && let Some(x) =
                        self.pick_var(|g, id| g.vars[id].ty == Ty::Arc && g.movable(id))
                {
                    return Some(Val::int(self.move_var(x)));
                }
                if self.chance(0.3)
                    && let Some(x) = self.pick_ty(Ty::Arc)
                {
                    let n = self.use_var(x);
                    return Some(Val::int(format!("arc_clone(&{n})")).calling(true));
                }
                let cap = self.cap(CapK::Alloc)?;
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("arc[{cap}]({})", v.code)).calling(true))
            }
            Ty::Pin => {
                self.need("Pin");
                // Sloppy: moving a `fix` value (R-NoMove).
                if self.chance(self.sloppy * 0.5)
                    && let Some(x) = self.pick_ty(Ty::Pin)
                {
                    return Some(Val::int(self.move_var(x)));
                }
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("Pin {{ n: {} }}", v.code)).calling(v.calls))
            }
            Ty::Atomic => {
                let v = self.int(d.saturating_sub(1));
                Some(Val::int(format!("atomic({})", v.code)).calling(true))
            }
            Ty::Flt(f) => Some(self.float_expr(f, d, false)),
            Ty::FP => Some(self.fp_value(d.saturating_sub(1))),
            Ty::Vec(s) => Some(self.vec_expr(s, d)),
            Ty::VS => Some(self.vs_value(d.saturating_sub(1))),
            Ty::Owner(_) | Ty::Cap(_) => None,
        }
    }

    /// The region a homed `L[r]` field points into: usually `r`, sometimes another (R-Home).
    fn home_src(&mut self, r: usize) -> usize {
        if self.chance(0.1)
            && let Some(o) = self.pick_region(false, false)
        {
            return o;
        }
        r
    }

    // ------------------------------------------------------------ closures and helpers

    fn closure_lit(&mut self, k: ClosK, d: u32) -> (Val, Summary) {
        self.frames.push(Frame {
            start: self.vars.len(),
            is_fn: false,
            params: Vec::new(),
            caps: Deps::new(),
            stores: Vec::new(),
        });
        self.no_move += 1;
        self.push_scope();
        let (params, ret_ty) = match k {
            ClosK::Int => ("", "Int"),
            ClosK::Ref => ("", "&Int"),
            ClosK::Arg => ("p", "Int"),
            ClosK::Store => ("p", "Unit"),
            ClosK::Unit => ("", "Unit"),
            ClosK::IntInt => ("a", "Int"),
        };
        let mut param_text = String::new();
        if !params.is_empty() {
            let pname = self.fresh(params);
            let (pty, deps) = if k == ClosK::IntInt {
                (Ty::Int, Deps::new())
            } else {
                (Ty::Ref, deps1(Dep::Param(0)))
            };
            param_text = format!("{pname}: {}", self.ty_str(pty).expect("param type"));
            self.declare(pname, pty, deps);
        }
        let mut stmts = Vec::new();
        let nstmts = match k {
            ClosK::Store | ClosK::Unit => 1 + self.rng.below(2),
            _ => self.rng.below(2),
        };
        for _ in 0..nstmts {
            self.closure_stmt(&mut stmts, d, k);
        }
        let (tail, mut ret) = match k {
            ClosK::Int | ClosK::Arg | ClosK::IntInt => {
                let v = self.int(d.min(2));
                (Some(v.code), Deps::new())
            }
            ClosK::Ref => {
                let v = self.reference(d.min(2));
                (Some(v.code), v.deps)
            }
            ClosK::Store | ClosK::Unit => (None, Deps::new()),
        };
        let mut sink = Vec::new();
        self.close_scope(&mut sink);
        self.no_move -= 1;
        let f = self.frames.pop().expect("frame");
        // A result borrowed through a capture depends on the capture.
        if !ret.is_empty() {
            ret.extend(f.caps.iter().copied());
        }
        let body = render_block(&stmts, tail.as_deref());
        let code = format!("|{param_text}| -> {ret_ty} {body}");
        (
            Val::new(code, f.caps),
            Summary {
                ret,
                stores: f.stores,
            },
        )
    }

    /// Statements allowed in closure bodies: no new obligations, no moves of captures.
    fn closure_stmt(&mut self, out: &mut Vec<String>, d: u32, k: ClosK) {
        let choice = match (k, self.rng.below(25)) {
            (ClosK::Store, _) | (_, 0) => 0,
            (_, 1..=8) => 2,
            _ => 3,
        };
        match choice {
            0 => {
                // Store a borrow into a captured S / &Int / &mut S.
                let Some(x) = self.pick_var(|g, id| {
                    matches!(g.vars[id].ty, Ty::S(_) | Ty::Ref | Ty::MutS(_) | Ty::MutRef)
                }) else {
                    out.push("event(\"c\");".into());
                    return;
                };
                let src = if let Some(p) = self
                    .scopes
                    .last()
                    .and_then(|s| s.iter().copied().find(|&id| self.vars[id].ty == Ty::Ref))
                    && self.chance(0.7)
                {
                    Val::new(self.use_var(p), deps1(Dep::Param(0)))
                } else {
                    self.reference(d.saturating_sub(1))
                };
                out.push(self.store_ref(x, src));
            }
            2 => {
                if let Some(x) =
                    self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::Int | Ty::MutInt))
                {
                    let v = self.int(d.saturating_sub(1));
                    let n = self.use_var(x);
                    let star = if self.vars[x].ty == Ty::MutInt {
                        "*"
                    } else {
                        ""
                    };
                    out.push(format!("{star}{n} = {};", v.code));
                } else {
                    out.push("event(\"c\");".into());
                }
            }
            _ => self.effect_op(out, d),
        }
    }

    /// `x.r = src;` / `x = src;` / `*x = src;` for a borrow-holding local `x`.
    fn store_ref(&mut self, x: usize, src: Val) -> String {
        let ty = self.vars[x].ty;
        let n = self.use_var(x);
        let t = match ty {
            Ty::MutRef | Ty::MutS(_) => self.vars[x].target.unwrap_or(x),
            _ => x,
        };
        self.store_into(t, src.deps, ty == Ty::Ref);
        match ty {
            Ty::Ref => format!("{n} = {};", src.code),
            Ty::MutRef => format!("*{n} = {};", src.code),
            _ => format!("{n}.r = {};", src.code),
        }
    }

    /// A call to a generated helper returning `ret` (new or reused).
    fn helper_call(&mut self, ret: Ty, d: u32) -> Option<Val> {
        let existing: Vec<usize> = (0..self.helpers.len())
            .filter(|&i| self.helpers[i].ret == ret)
            .collect();
        let hi = if !existing.is_empty() && (self.chance(0.5) || self.in_helper) {
            self.rng.pick(&existing)
        } else if self.in_helper || self.helpers.len() >= MAX_HELPERS {
            return None;
        } else {
            self.gen_helper(ret)
        };
        let h = self.helpers[hi].clone();
        let mut caps = Vec::new();
        for k in &h.caps {
            caps.push(self.cap(*k)?);
        }
        let mut args = Vec::new();
        for &p in &h.params {
            args.push(self.expr(p, d)?);
        }
        let deps = self.apply_summary(&h.sum, &args);
        let caps = bracket(&caps);
        let mut args: Vec<String> = args.into_iter().map(|a| a.code).collect();
        if h.rec {
            args.insert(0, self.rng.pick(&["0", "1", "2", "3"]).into());
        }
        Some(Val::new(format!("{}{caps}({})", h.name, args.join(", ")), deps).calling(true))
    }

    fn gen_helper(&mut self, ret: Ty) -> usize {
        self.rng.span_start(SPAN_HELPER);
        let rec = ret == Ty::Int && self.chance(0.25);
        let name = self.fresh(if rec { "rec" } else { "h" });
        let mut caps = Vec::new();
        let vis_caps: Vec<CapK> = (self.visible().into_iter())
            .filter_map(|id| match self.vars[id].ty {
                Ty::Cap(k) => Some(k),
                _ => None,
            })
            .collect();
        for k in [
            CapK::Throw,
            CapK::Park,
            CapK::LPark,
            CapK::Fx,
            CapK::Rd,
            CapK::Get,
            CapK::Hold,
            CapK::Fs,
            CapK::Mv,
        ] {
            if self.chance(0.3) && vis_caps.contains(&k) {
                caps.push(k);
            }
        }
        let nparams = 1 + self.rng.below(3);
        let mut params = Vec::new();
        for _ in 0..nparams {
            params.push(self.rng.pick(&[
                Ty::Int,
                Ty::Ref,
                Ty::Ref,
                Ty::MutS(false),
                Ty::MutRef,
                Ty::MutInt,
                Ty::FnUnit,
                Ty::FnUnit,
            ]));
        }
        // A helper returning a borrow needs something to return (else R-Escape, by design).
        if ret == Ty::Ref && !params.contains(&Ty::Ref) && self.chance(0.9) {
            params.push(Ty::Ref);
        }
        // Enter a fresh function frame.
        let saved = (self.floor, self.no_move, self.stmt_budget);
        let saved_loop = (self.loop_floor, self.loops);
        (self.loop_floor, self.loops) = (0, 0);
        let floor = self.enter_guard_scope();
        self.frames.push(Frame {
            start: self.vars.len(),
            is_fn: true,
            params: Vec::new(),
            caps: Deps::new(),
            stores: Vec::new(),
        });
        self.push_scope();
        self.floor = self.scopes.len() - 1;
        self.no_move = 0;
        self.in_helper = true;
        self.stmt_budget = 6;
        let mut cap_text = Vec::new();
        for &k in &caps {
            let ef = cap_effect(k);
            if !matches!(k, CapK::Throw | CapK::Mv) {
                self.need(ef);
            }
            let n = self.fresh(&format!("h{}", ef.to_ascii_lowercase()));
            cap_text.push(format!("{n}: {ef}"));
            self.declare(n, Ty::Cap(k), Deps::new());
        }
        let mut param_text = Vec::new();
        let mut pids = Vec::new();
        for (j, &p) in params.iter().enumerate() {
            if matches!(p, Ty::MutS(_)) {
                self.need("S");
            }
            let n = self.fresh("q");
            param_text.push(format!("{n}: {}", self.ty_str(p).expect("param type")));
            let deps = if matches!(p, Ty::Int) {
                Deps::new()
            } else {
                deps1(Dep::Param(j))
            };
            let id = self.declare(n, p, deps.clone());
            if matches!(p, Ty::FnRef | Ty::FnUnit) {
                self.vars[id].sum = Some(Summary {
                    ret: deps,
                    stores: Vec::new(),
                });
            }
            self.vars[id].pinned = true;
            pids.push(id);
        }
        self.frames.last_mut().expect("frame").params = pids;
        let mut stmts = Vec::new();
        let z = self.fresh("base");
        stmts.push(format!("let {z} = {};", self.lit().code));
        let id = self.declare(z, Ty::Int, Deps::new());
        self.vars[id].pinned = true;
        let n = self.rng.below(4);
        let base = rec.then(|| self.int(1));
        for _ in 0..n {
            self.stmt(&mut stmts, 2);
        }
        if rec {
            let cap_names: Vec<String> = self.scopes[self.floor]
                .iter()
                .filter(|&&id| matches!(self.vars[id].ty, Ty::Cap(_)))
                .map(|&id| self.vars[id].name.clone())
                .collect();
            let args: String = self
                .frames
                .last()
                .expect("frame")
                .params
                .iter()
                .map(|&id| format!(", {}", self.vars[id].name))
                .collect();
            let caps_s = bracket(&cap_names);
            let g = self.guard();
            self.bind_int(&mut stmts, "r", format!("{name}{caps_s}(n -% 1{args}){g}"));
        }
        let (_, tail) = self.tail_value(ret, &mut stmts);
        self.close_scope(&mut stmts);
        (self.loop_floor, self.loops) = saved_loop;
        let f = self.frames.pop().expect("frame");
        (self.floor, self.no_move, self.stmt_budget) = saved;
        self.guard_floor = floor;
        self.in_helper = false;
        let ret_s = self.ty_str(ret).expect("ret type");
        let caps_s = bracket(&cap_text);
        let body = match base {
            Some(b) => {
                // `base…` is declared first; the recursion bottoms out before any statement.
                let first = stmts.remove(0);
                let rest = render_block(&stmts, Some(&tail.code));
                let ite = format!("if n < 1 {{ {} }} else {rest}", b.code);
                render_block(&[first], Some(&ite))
            }
            None => render_block(&stmts, Some(&tail.code)),
        };
        let rec_param = if rec { "n: Int, " } else { "" };
        let vis = if self.chance(0.2) { "pub " } else { "" };
        let bound = if self.chance(0.12) {
            let mut atoms: Vec<&str> = caps.iter().map(|&k| cap_effect(k)).collect();
            atoms.push("diverge");
            if self.chance(self.sloppy) {
                let i = self.rng.below(atoms.len());
                atoms.remove(i);
            }
            let ground = if atoms.last() == Some(&"diverge") {
                atoms.pop();
                "diverge"
            } else {
                ""
            };
            let al = self.fresh("bound");
            self.items.push(format!(
                "limit {al} = names only {{{}}} ground {{{ground}}};",
                atoms.join(", ")
            ));
            format!(" within {al}")
        } else {
            String::new()
        };
        self.items.push(format!(
            "{vis}fn {name}{caps_s}({rec_param}{}) -> {ret_s}{bound} {body}",
            param_text.join(", ")
        ));
        self.helpers.push(Helper {
            name,
            caps,
            params,
            ret,
            sum: Summary {
                ret: tail.deps,
                stores: f.stores,
            },
            rec,
        });
        self.rng.span_end();
        self.helpers.len() - 1
    }

    /// Generates the block's tail value (of type `ret`, or `Int` if none can be built); if
    /// obligations are live, binds it first so the cleanup can run before it is returned.
    fn tail_value(&mut self, ret: Ty, stmts: &mut Vec<String>) -> (Ty, Val) {
        // The scope's own locals are about to die: avoid borrowing them, unless sloppy.
        let frame_params = self
            .frames
            .last()
            .filter(|f| f.is_fn)
            .map(|f| f.params.clone())
            .unwrap_or_default();
        let dying: BTreeSet<usize> = self
            .scopes
            .last()
            .into_iter()
            .flatten()
            .copied()
            .filter(|id| !frame_params.contains(id))
            .collect();
        let saved = std::mem::replace(&mut self.dying, dying);
        let (ret, v) = match self.expr(ret, 2) {
            Some(v) => (ret, v),
            None => (Ty::Int, self.int(1)),
        };
        self.dying = saved;
        let pending = self.scopes.last().is_some_and(|s| {
            s.iter()
                .any(|&id| self.vars[id].st == St::Live && self.consume_code(id).is_some())
        });
        if !pending {
            return (ret, v);
        }
        let tmp = self.fresh("v");
        stmts.push(format!("let {tmp} = {};", v.code));
        let id = self.declare(tmp.clone(), ret, v.deps.clone());
        // The temporary is returned, not killed with the scope.
        self.scopes.last_mut().expect("scope").retain(|&x| x != id);
        // Close obligations now so the tail is last.
        self.consume_scope(stmts);
        let tail = Val::new(tmp, v.deps).pointing(v.target);
        (ret, tail)
    }

    // ------------------------------------------------------------ guards

    /// ` on_abort { … }` consuming live obligations, or `""`.
    fn guard(&mut self) -> String {
        let obs = self.obligations();
        if obs.is_empty() {
            return if self.chance(0.05) {
                " on_abort { event(\"g\") }".into()
            } else {
                String::new()
            };
        }
        if self.chance(0.08) {
            return String::new();
        }
        let toks: Vec<usize> = obs
            .iter()
            .copied()
            .filter(|&id| self.vars[id].ty == Ty::Tok)
            .collect();
        if obs.len() == 1 && toks.len() == 1 && self.chance(0.4) {
            return format!(" on_abort {}", self.vars[toks[0]].name);
        }
        let mut parts = Vec::new();
        let skip = if self.chance(0.08) {
            Some(self.rng.below(obs.len()))
        } else {
            None
        };
        for (i, &id) in obs.iter().enumerate().rev() {
            if Some(i) == skip {
                continue;
            }
            let c = self.consume_code(id).expect("obligation");
            if self.vars[id].ty == Ty::Tok && self.chance(0.4) {
                parts.push(format!("rollback({});", self.vars[id].name));
            } else {
                parts.push(c);
            }
        }
        if self.chance(0.15) {
            parts.push("event(\"cleanup\");".into());
        }
        if self.chance(0.06) {
            // Cleanup that may itself abort or suspend (R-OnAbort).
            let mut extra = Vec::new();
            self.no_move += 1;
            self.effect_op(&mut extra, 0);
            self.no_move -= 1;
            parts.extend(extra);
        }
        format!(" on_abort {{ {} }}", parts.join(" "))
    }

    // ------------------------------------------------------------ statements

    fn stmt(&mut self, out: &mut Vec<String>, d: u32) {
        if self.stmt_budget == 0 {
            return;
        }
        self.stmt_budget -= 1;
        self.rng.span_start(SPAN_STMT);
        let w = self.area_w;
        let area = self.rng.weighted(&w);
        match area {
            0 => self.borrow_stmt(out, d),
            1 => self.closure_area_stmt(out, d),
            2 => self.region_stmt(out, d),
            3 => self.effect_stmt(out, d),
            4 => self.copy_stmt(out, d),
            5 => self.concurrency_stmt(out, d),
            6 => self.realtime_stmt(out, d),
            7 => self.ext_stmt(out, d),
            8 => self.hole_stmt(out, d),
            9 => self.exec_stmt(out, d),
            10 => self.enum_stmt(out),
            11 => self.const_stmt(out),
            _ => unreachable!("weighted draws below AREAS"),
        }
        self.rng.span_end();
    }

    /// `let name = init;` for an `Int` the model may read (never shadowing, unlike `let_val`).
    fn let_int(&mut self, out: &mut Vec<String>, name: String, init: impl std::fmt::Display) {
        out.push(format!("let {name} = {init};"));
        self.declare(name, Ty::Int, Deps::new());
    }

    /// `let_int` under a fresh name with prefix `p`.
    fn bind_int(&mut self, out: &mut Vec<String>, p: &str, init: impl std::fmt::Display) {
        let name = self.fresh(p);
        self.let_int(out, name, init);
    }

    fn let_val(&mut self, out: &mut Vec<String>, ty: Ty, v: Val, annotate: f64) -> usize {
        let name = self.let_name(match ty {
            Ty::Int => "x",
            Ty::Ref => "b",
            Ty::S(_) => "s",
            Ty::Owner(_) => "a",
            _ => "v",
        });
        // `queue()` takes its element type from the annotation.
        let ann = if ty == Ty::Queue || self.chance(annotate) {
            self.ty_str(ty)
                .map(|t| format!(": {t}"))
                .unwrap_or_default()
        } else {
            String::new()
        };
        out.push(format!("let {name}{ann} = {};", v.code));
        let id = self.declare(name, ty, v.deps);
        self.vars[id].target = v.target;
        id
    }

    /// `v` plus a guard for live obligations when it makes a call (which may abort).
    fn guarded(&mut self, mut v: Val) -> Val {
        if v.calls {
            let g = self.guard();
            v.code.push_str(&g);
        }
        v
    }

    fn let_expr(&mut self, out: &mut Vec<String>, ty: Ty, d: u32) -> Option<usize> {
        let v = self.expr(ty, d)?;
        let v = self.guarded(v);
        let ann = if matches!(ty, Ty::Home(_)) { 0.6 } else { 0.2 };
        Some(self.let_val(out, ty, v, ann))
    }

    fn borrow_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(15) {
            0 | 1 => {
                self.let_expr(out, Ty::Ref, d);
            }
            2 => {
                let c = self.chance(0.3);
                self.let_expr(out, Ty::S(c), d);
            }
            3 | 4 => {
                if let Some(x) = self.pick_var(|g, id| {
                    matches!(g.vars[id].ty, Ty::S(_) | Ty::Ref | Ty::MutS(_) | Ty::MutRef)
                }) {
                    let src = self.reference(d);
                    let s = self.store_ref(x, src);
                    out.push(s);
                } else {
                    self.let_expr(out, Ty::Ref, d);
                }
            }
            5 => {
                let t = self
                    .rng
                    .pick(&[Ty::MutS(false), Ty::MutS(true), Ty::MutRef, Ty::MutInt]);
                if self.let_expr(out, t, d).is_none() {
                    self.let_expr(out, Ty::Int, d);
                }
            }
            6 => {
                // Calls storing through `&mut`.
                match self.rng.below(3) {
                    k @ (0 | 1) => {
                        let (ty, f) = if k == 0 {
                            (Ty::MutS(false), "set")
                        } else {
                            (Ty::MutRef, "set_ref")
                        };
                        if let Some(dst) = self.expr(ty, d) {
                            self.need(f);
                            let src = self.reference(d);
                            if let Some(t) = dst.target {
                                self.store_into(t, src.deps, false);
                            }
                            out.push(format!("{f}({}, {});", dst.code, src.code));
                        }
                    }
                    _ => {
                        if let Some(dst) = self.expr(Ty::MutInt, d) {
                            self.need("store");
                            let v = self.int(d);
                            out.push(format!("store({}, {});", dst.code, v.code));
                        }
                    }
                }
            }
            7 => {
                if let Some(x) = self.pick_ty(Ty::MutInt) {
                    let v = self.int(d);
                    out.push(format!("*{} = {};", self.use_var(x), v.code));
                } else if let Some(x) = self.pick_ty(Ty::Int) {
                    let v = self.int(d);
                    out.push(format!("{} = {};", self.use_var(x), v.code));
                }
            }
            8 | 9 => self.block_stmt(out, d),
            10 | 11 => self.let_block(out, d),
            12 => self.if_stmt(out, d),
            13 => {
                let ty = self.rng.pick(&[Ty::Int, Ty::Ref]);
                if let Some(v) = self.helper_call(ty, d) {
                    self.let_val(out, ty, v, 0.0);
                }
            }
            _ => {
                if let Some(v) = self.observe() {
                    self.let_val(out, Ty::Int, v, 0.0);
                }
            }
        }
    }

    fn closure_area_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(8) {
            0..=2 => {
                let ty = self.rng.pick(&[
                    Ty::FnInt,
                    Ty::FnInt,
                    Ty::FnInt,
                    Ty::FnArg,
                    Ty::FnArg,
                    Ty::FnUnit,
                    Ty::FnUnit,
                    Ty::FnUnit,
                    Ty::FnRef,
                    Ty::FnStore,
                ]);
                let k = ClosK::of(ty).expect("fn type");
                let (v, sum) = self.closure_lit(k, d.min(2));
                let id = self.let_val(out, ty, v, 0.15);
                self.vars[id].sum = Some(sum);
            }
            3 => {
                // Call a stored closure.
                let Some(f) = self.pick_var(|g, id| {
                    matches!(
                        g.vars[id].ty,
                        Ty::FnInt | Ty::FnRef | Ty::FnArg | Ty::FnStore
                    )
                }) else {
                    return self.borrow_stmt(out, d);
                };
                let ty = self.vars[f].ty;
                match ty {
                    Ty::FnStore => {
                        let a = self.reference(d);
                        let sum = self.vars[f].sum.clone().unwrap_or_default();
                        let n = self.use_var(f);
                        self.apply_summary(&sum, std::slice::from_ref(&a));
                        if self.chance(0.5) {
                            self.need("apply_store");
                            out.push(format!("apply_store({n}, {});", a.code));
                        } else {
                            out.push(format!("{n}({});", a.code));
                        }
                    }
                    Ty::FnRef => {
                        let sum = self.vars[f].sum.clone().unwrap_or_default();
                        let mut deps = self.apply_summary(&sum, &[]);
                        deps.extend(self.vars[f].deps.iter().copied());
                        let n = self.use_var(f);
                        self.let_val(out, Ty::Ref, Val::new(format!("{n}()"), deps), 0.2);
                    }
                    _ => {
                        let v = self.read(f);
                        self.let_val(out, Ty::Int, v, 0.0);
                    }
                }
            }
            4 => {
                // Inline closure passed straight to a helper.
                let ty = self.rng.pick(&[Ty::Int, Ty::Ref]);
                self.let_expr(out, ty, d + 1);
            }
            5 => self.let_block(out, d),
            6 => self.callback_stmt(out, d),
            _ => self.if_stmt(out, d),
        }
    }

    fn region_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let have =
            (1..self.regions.len()).any(|r| self.regions[r].alive && self.holder_of(r).is_some());
        let choice = if !have && self.chance(0.7) {
            0
        } else if have && self.chance(0.5) {
            self.rng.pick(&[2, 3, 4, 4, 5, 7, 9, 10, 16])
        } else {
            self.rng.below(18)
        };
        match choice {
            0 | 1 => {
                let tracked = self.chance(0.35);
                self.new_owner(out, tracked);
            }
            2 | 3 => {
                if let Some(r) = self.pick_region(false, false) {
                    let tracked = self.regions[r].tracked;
                    let ty = if tracked && self.chance(0.4) {
                        Ty::RefG(r)
                    } else {
                        Ty::RefN(r)
                    };
                    self.let_expr(out, ty, d);
                } else {
                    self.region_stmt(out, d)
                }
            }
            4 => {
                if let Some(r) = self.pick_region(false, false) {
                    let ty = if self.chance(0.5) {
                        Ty::Home(r)
                    } else {
                        Ty::RefL(r)
                    };
                    self.let_expr(out, ty, d);
                }
            }
            5 | 6 => {
                if let Some(r) = self.pick_region(true, false) {
                    self.let_expr(out, Ty::BoxN(r), d);
                }
            }
            7 => {
                // Stores through region references.
                let Some(x) = self.pick_var(|g, id| {
                    matches!(
                        g.vars[id].ty,
                        Ty::RefN(_) | Ty::RefL(_) | Ty::Home(_) | Ty::BoxN(_)
                    )
                }) else {
                    return;
                };
                let ty = self.vars[x].ty;
                match ty {
                    Ty::RefL(r) | Ty::Home(r) => {
                        let src = self.home_src(r);
                        if let Some(v) = self.expr(Ty::RefN(src), d) {
                            let n = self.use_var(x);
                            self.store_into(x, v.deps, false);
                            out.push(format!("{n}.to = {};", v.code));
                        }
                    }
                    _ => {
                        let v = self.int(d);
                        out.push(format!("{}.x = {};", self.use_var(x), v.code));
                    }
                }
            }
            8 => {
                // Consume a box: destroy or move.
                if let Some(x) =
                    self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::BoxN(_)) && g.movable(id))
                {
                    if self.chance(0.6) {
                        let c = self.consume(x);
                        out.push(c);
                    } else {
                        let ty = self.vars[x].ty;
                        let deps = self.vars[x].deps.clone();
                        let n = self.move_var(x);
                        self.let_val(out, ty, Val::new(n, deps), 0.2);
                    }
                }
            }
            9 => {
                // End an owner: destroy, move, or consume by a call.
                let Some(x) =
                    self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::Owner(_)) && g.movable(id))
                else {
                    return;
                };
                let Ty::Owner(r) = self.vars[x].ty else {
                    unreachable!()
                };
                if self.regions[r].active > 0 && !self.chance(self.sloppy) {
                    return;
                }
                match self.rng.below(3) {
                    0 => {
                        let n = self.use_var(x);
                        self.kill_region_if_held(x);
                        self.vars[x].st = St::Moved;
                        out.push(format!("destroy {n};"));
                    }
                    1 => {
                        let n = self.move_var(x);
                        let id = self.let_val(out, Ty::Owner(r), Val::int(n), 0.0);
                        self.regions[r].holder = Some(id);
                    }
                    _ => {
                        if self.regions[r].tracked {
                            return;
                        }
                        self.need("eat_arena");
                        let n = self.move_var(x);
                        self.regions[r].alive = false;
                        out.push(format!("eat_arena({n});"));
                    }
                }
            }
            10 | 11 => self.activation(out, d),
            12 => self.let_block(out, d),
            13 => self.block_stmt(out, d),
            14 => self.if_stmt(out, d),
            _ => {
                if let Some(v) = self.observe() {
                    self.let_val(out, Ty::Int, v, 0.0);
                }
            }
        }
    }

    fn activation(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(r) = self.pick_region(false, false) else {
            return;
        };
        let Some(h) = self.holder_of(r) else { return };
        let n = self.use_var(h);
        self.regions[r].active += 1;
        if self.chance(0.5) {
            let (stmts, _) = self.sub_block(d, None);
            out.push(format!("with {n} {};", render_block(&stmts, None)));
        } else {
            let want = self.rng.pick(&[Ty::Int, Ty::BoxN(r), Ty::Ref, Ty::RefN(r)]);
            let (stmts, tail) = self.sub_block(d, Some(want));
            let (tty, tv) = tail.expect("tail");
            let body = render_block(&stmts, Some(&tv.code));
            self.let_val(out, tty, Val::new(format!("with {n} {body}"), tv.deps), 0.3);
        }
        self.regions[r].active = self.regions[r].active.saturating_sub(1);
    }

    fn copy_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(7) {
            0 => {
                self.let_expr(out, Ty::P, d);
            }
            1 => {
                // `W` copies; `N` moves (contrast for copy semantics).
                let ty = if self.chance(0.6) { Ty::W } else { Ty::N };
                self.let_expr(out, ty, d);
            }
            2 => {
                // Copy then mutate the copy.
                if let Some(x) =
                    self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::P | Ty::W | Ty::S(true)))
                {
                    let ty = self.vars[x].ty;
                    let deps = self.vars[x].deps.clone();
                    let n = self.use_var(x);
                    let c = self.let_val(out, ty, Val::new(n, deps), 0.3);
                    let cn = self.vars[c].name.clone();
                    match ty {
                        Ty::P => out.push(format!("{cn}.x = {};", self.int(d).code)),
                        Ty::W => out.push(format!("{cn}.p.x = {};", self.int(d).code)),
                        _ => {
                            let src = self.reference(d);
                            let s = self.store_ref(c, src);
                            out.push(s);
                        }
                    }
                } else {
                    self.let_expr(out, Ty::P, d);
                }
            }
            3 => {
                if let Some(x) = self.pick_var(|g, id| matches!(g.vars[id].ty, Ty::P | Ty::W)) {
                    let f = if self.vars[x].ty == Ty::W { "p.x" } else { "x" };
                    let v = self.int(d);
                    out.push(format!("{}.{f} = {};", self.use_var(x), v.code));
                }
            }
            4 => {
                let c = self.chance(0.5);
                self.let_expr(out, Ty::S(c), d);
            }
            5 => {
                self.let_expr(out, Ty::MutInt, d);
            }
            _ => self.let_block(out, d),
        }
    }

    /// `{ stmts }` with an optional typed tail. Returns statements and `(type, value)`.
    fn sub_block(&mut self, d: u32, want: Option<Ty>) -> (Vec<String>, Option<(Ty, Val)>) {
        self.rng.span_start(SPAN_BLOCK);
        self.push_scope();
        let mut stmts = Vec::new();
        let n = 1 + self.rng.below(4);
        for _ in 0..n {
            self.stmt(&mut stmts, d.saturating_sub(1));
        }
        let tail = want.map(|w| {
            let w = self.concretise(w);
            self.tail_value(w, &mut stmts)
        });
        self.close_scope(&mut stmts);
        self.rng.span_end();
        (stmts, tail)
    }

    /// Resolves region-indexed wants against the regions visible now (fallback `Int`).
    fn concretise(&mut self, w: Ty) -> Ty {
        match w {
            Ty::RefN(r) | Ty::BoxN(r) | Ty::Home(r) if !self.regions[r].alive => Ty::Int,
            Ty::RefN(_) | Ty::Home(_) if self.chance(0.5) => match self.pick_region(false, false) {
                Some(r) if matches!(w, Ty::Home(_)) => Ty::Home(r),
                Some(r) => Ty::RefN(r),
                None => Ty::Int,
            },
            _ => w,
        }
    }

    fn block_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        if d == 0 {
            return;
        }
        let (stmts, _) = self.sub_block(d, None);
        out.push(format!("{};", render_block(&stmts, None)));
    }

    fn block_want(&mut self) -> Ty {
        let mut wants = vec![
            Ty::Int,
            Ty::Ref,
            Ty::Ref,
            Ty::S(false),
            Ty::S(true),
            Ty::P,
            Ty::FnInt,
        ];
        if self.chance(0.1) {
            wants.push(Ty::FnRef);
        }
        if let Some(r) = self.pick_region(true, false) {
            wants.push(Ty::BoxN(r));
            if r != 0 {
                wants.push(Ty::RefN(r));
                wants.push(Ty::Home(r));
            }
        }
        self.rng.pick(&wants)
    }

    fn let_block(&mut self, out: &mut Vec<String>, d: u32) {
        if d == 0 {
            return self.borrow_stmt(out, 0);
        }
        let want = self.block_want();
        let (stmts, tail) = self.sub_block(d, Some(want));
        let (ty, v) = tail.expect("tail");
        let code = render_block(&stmts, Some(&v.code));
        self.let_val(out, ty, Val { code, ..v }, 0.2);
    }

    fn if_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        if d == 0 {
            return;
        }
        let c = self.cond().code;
        let base = self.vars.len();
        let snap = self.snapshot();
        let value = self.chance(0.35);
        let want = if value {
            Some(self.rng.pick(&[Ty::Int, Ty::Ref, Ty::S(true), Ty::P]))
        } else {
            None
        };
        let (mut sa, ta) = self.sub_block(d, want);
        let after_a = self.snapshot();
        self.restore(snap);
        let (mut sb, tb) = self.sub_block(d, want);
        let (ea, eb) = self.join(after_a, base);
        sa.extend(ea);
        sb.extend(eb);
        match (ta, tb) {
            (Some((ty, va)), Some((_, vb))) => {
                let mut deps = va.deps;
                deps.extend(vb.deps);
                let code = format!(
                    "if {c} {} else {}",
                    render_block(&sa, Some(&va.code)),
                    render_block(&sb, Some(&vb.code))
                );
                self.let_val(out, ty, Val::new(code, deps), 0.2);
            }
            _ => out.push(format!(
                "if {c} {} else {};",
                render_block(&sa, None),
                render_block(&sb, None)
            )),
        }
    }

    // ------------------------------------------------------------ effects

    /// A single effect operation using capabilities in scope (no new obligations).
    fn effect_op(&mut self, out: &mut Vec<String>, d: u32) {
        let arm = EFFECT_ARMS[self.rng.below(EFFECT_ARMS.len())];
        self.effect_op_arm(out, d, arm);
    }

    /// Arm `arm` of `effect_op`; an arm whose capability is missing emits an `event`.
    fn effect_op_arm(&mut self, out: &mut Vec<String>, d: u32, arm: EffArm) {
        let g = self.guard_if_free();
        match arm {
            EffArm::Throw => {
                if let Some(c) = self.cap(CapK::Throw) {
                    let cond = self.cond().code;
                    out.push(format!(
                        "if {cond} {{ {c}.throw(\"e\") }} else {{ () }}{g};"
                    ));
                    return;
                }
            }
            EffArm::ThrowIf => {
                if let Some(c) = self.cap(CapK::Throw) {
                    self.need("throw_if");
                    let v = self.simple_int();
                    out.push(format!("throw_if[{c}]({}){g};", v.code));
                    return;
                }
            }
            EffArm::Park => {
                if let Some(id) = self.cap_id(CapK::Park) {
                    let p = self.use_var(id);
                    if self.chance(0.3) {
                        self.need("park_twice");
                        out.push(format!("park_twice[{p}](){g};"));
                    } else {
                        out.push(format!("{p}.park(){g};"));
                    }
                    self.vars[id].performed = true;
                    return;
                }
            }
            EffArm::LPark => {
                if let Some(id) = self.cap_id(CapK::LPark) {
                    let p = self.use_var(id);
                    out.push(format!("{p}.lpark(){g};"));
                    self.vars[id].performed = true;
                    return;
                }
            }
            EffArm::CallUnit => {
                if let Some(f) = self.pick_ty(Ty::FnUnit) {
                    let sum = self.vars[f].sum.clone().unwrap_or_default();
                    self.apply_summary(&sum, &[]);
                    out.push(format!("{}(){g};", self.use_var(f)));
                    return;
                }
            }
            EffArm::Io => {
                // Sometimes on `main`'s executor (or the one a helper is passed): the whole
                // task moves.
                let mv = if self.chance(0.2) {
                    self.cap(CapK::Mv)
                } else {
                    None
                };
                if let Some(io) = mv.or_else(|| self.cap(CapK::Io)) {
                    if self.chance(0.3) {
                        self.need("wait");
                        out.push(format!("wait[{io}](){g};"));
                    } else {
                        out.push(format!("{io}.readable(){g};"));
                    }
                    return;
                }
            }
            EffArm::Task if d > 0 => {
                // A `held` argument is a closure literal (R-Held).
                if let Some(n) = self.cap(CapK::Tasks)
                    && let Some(k) = ClosK::of(Ty::FnUnit)
                {
                    let (f, sum) = self.closure_lit(k, d - 1);
                    self.apply_summary(&sum, &[]);
                    out.push(format!("{n}.spawn({}){g};", f.code));
                    return;
                }
            }
            EffArm::Fail => {
                if self.chance(0.5)
                    && let Some(a) = self.cap(CapK::Signal)
                {
                    out.push(format!("{a}.store(\"s\");"));
                    return;
                }
                if self.chance(0.2)
                    && let Some(p) = self.cap(CapK::Process)
                {
                    let cond = self.cond().code;
                    out.push(format!("if {cond} {{ {p}.abort() }} else {{ () }};"));
                    return;
                }
                if let Some(p) = self.cap(CapK::Panic) {
                    let cond = self.cond().code;
                    out.push(format!(
                        "if {cond} {{ {p}.panic(\"p\") }} else {{ () }}{g};"
                    ));
                    return;
                }
            }
            EffArm::Fork if d > 0 => {
                // One task on an executor installed for it: the task form of a one-child
                // cross-thread nursery.
                if let Some(al) = self.cap(CapK::Alloc)
                    && let Some(w) = self.texec(&al)
                    && let Some(k) = ClosK::of(Ty::FnUnit)
                {
                    let (f, sum) = self.closure_lit(k, d - 1);
                    self.apply_summary(&sum, &[]);
                    let ex = self.fresh("ex");
                    out.push(format!("with {ex} = {w} {{ {ex}.spawn({}) }}{g};", f.code));
                    return;
                }
            }
            EffArm::Fx => {
                if let Some(c) = self.cap(CapK::Fx) {
                    let v = self.simple_int();
                    out.push(format!("{c}.fx({}){g};", v.code));
                    return;
                }
            }
            EffArm::Rd => {
                if let Some(id) = self.pick_var(|g, id| g.vars[id].ty == Ty::Cap(CapK::Rd)) {
                    let c = self.use_var(id);
                    match self.rng.below(3) {
                        0 => {
                            let mut deps = self.vars[id].deps.clone();
                            deps.insert(Dep::Var(id));
                            let v = Val::new(format!("{c}.peek()"), deps);
                            self.let_val(out, Ty::Ref, v, 0.3);
                        }
                        1 if let Some(m) = self.expr(Ty::MutInt, d) => {
                            out.push(format!("{c}.bump({}){g};", m.code));
                        }
                        _ => {
                            let a = self.reference(d.saturating_sub(1));
                            out.push(format!("{c}.rd({}){g};", a.code));
                        }
                    }
                    return;
                }
            }
            EffArm::Get => {
                if let Some(c) = self.cap(CapK::Get) {
                    out.push(format!("{c}.get(){g};"));
                    return;
                }
            }
            EffArm::Hold => {
                if let Some(c) = self.cap(CapK::Hold) {
                    let a = self.reference(d.saturating_sub(1));
                    out.push(format!("{c}.hold({}){g};", a.code));
                    return;
                }
            }
            EffArm::Boom => {
                if let Some(c) = self.cap(CapK::Boom) {
                    let a = self.reference(d.saturating_sub(1));
                    let cond = self.cond().code;
                    out.push(format!(
                        "if {cond} {{ {c}.boom({}) }} else {{ () }}{g};",
                        a.code
                    ));
                    return;
                }
            }
            EffArm::Fs => {
                if let Some(fs) = self.cap(CapK::Fs) {
                    self.file_use(out, &fs);
                    return;
                }
            }
            EffArm::Shared => {
                if self.chance(0.6)
                    && let Some(c) = self.cap(CapK::Sh)
                {
                    out.push(format!("{c}.ping(){g};"));
                    return;
                }
                if let Some(a) = self.pick_ty(Ty::Atomic) {
                    let a = format!("&{}", self.use_var(a));
                    let s = self.atomic_update(&a);
                    out.push(s);
                    return;
                }
            }
            EffArm::Event | EffArm::Task | EffArm::Fork => {}
        }
        if self.chance(0.15) {
            // A hint that changes nothing (decision 3884), or a cache hint of a local, a borrow
            // checked as any is, which reads nothing (decision 9423).
            let s = match self.pick_ty(Ty::Int) {
                Some(id) if self.chance(0.5) => format!("prefetch(&{});", self.use_var(id)),
                _ => "spin_loop();".to_string(),
            };
            out.push(s);
            return;
        }
        if self.chance(0.1) {
            // A fence with nothing to order (decision 3898); sloppy: `Relaxed`, R-AtomicOrd.
            let ill = self.chance(self.sloppy);
            let f = self.fence_ord(ill, &["Acquire", "Release", "AcqRel", "SeqCst"]);
            out.push(f);
            return;
        }
        let e = self.fresh("e");
        out.push(format!("event(\"{e}\");"));
    }

    fn guard_if_free(&mut self) -> String {
        if self.no_move > 0 {
            String::new()
        } else {
            self.guard()
        }
    }

    fn effect_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(16) {
            0 | 1 => {
                let n = self.obligations().len();
                if n < 3 {
                    let ty = self.rng.pick(&[Ty::Tok, Ty::Tok, Ty::Guard]);
                    self.let_expr(out, ty, d);
                } else {
                    self.effect_op(out, d);
                }
            }
            2 => {
                // Consume an obligation, sometimes through an aborting consumer.
                let Some(x) = self.pick_var(|g, id| {
                    matches!(g.vars[id].ty, Ty::Tok | Ty::Guard | Ty::Queue) && g.movable(id)
                }) else {
                    return self.effect_op(out, d);
                };
                let ty = self.vars[x].ty;
                let n = self.vars[x].name.clone();
                if ty == Ty::Tok {
                    let form = self.rng.below(4);
                    if form == 3
                        && let Some(c) = self.cap(CapK::Throw)
                    {
                        self.need("consume_then");
                        self.consume(x);
                        let v = self.simple_int();
                        let g = self.guard();
                        out.push(format!("consume_then[{c}]({n}, {}){g};", v.code));
                        return;
                    }
                    self.consume(x);
                    out.push(match form {
                        0 => format!("finish({n});"),
                        1 => format!("discard {n};"),
                        _ => format!("rollback({n});"),
                    });
                } else {
                    let c = self.consume(x);
                    out.push(c);
                }
            }
            3 | 4 => self.effect_op(out, d),
            5 => {
                if self.cap(CapK::Throw).is_some() {
                    let c = self.cap(CapK::Throw).expect("throw cap");
                    self.need("parse");
                    let v = self.simple_int();
                    let v = if self.chance(0.4) {
                        format!("0 -% {}", v.code)
                    } else {
                        v.code
                    };
                    let g = self.guard();
                    self.let_val(out, Ty::Int, Val::int(format!("parse[{c}]({v}){g}")), 0.0);
                } else {
                    self.with_catch(out, d);
                }
            }
            6 => self.with_catch(out, d),
            7 => self.with_pool(out, d),
            8 | 9 => self.with_park(out, d),
            10 => self.callback_stmt(out, d),
            11 => {
                if d > 0 {
                    let (stmts, _) = self.sub_block(d, None);
                    out.push(format!("shield {};", render_block(&stmts, None)));
                }
            }
            12 => {
                // Queues outside handlers.
                if let Some(q) = self.pick_var(|g, id| g.vars[id].ty == Ty::Queue && g.movable(id))
                    && self.chance(0.6)
                {
                    let n = self.use_var(q);
                    let k = self.fresh("k");
                    let end = if self.chance(0.8) {
                        format!("resume {k}(())")
                    } else {
                        format!("cancel {k}")
                    };
                    out.push(format!("let {k} = pop({n}); {end};"));
                } else if self.obligations().len() < 3 {
                    self.let_expr(out, Ty::Queue, d);
                }
            }
            13 => {
                // Call a generated helper that may take capabilities.
                if let Some(v) = self.helper_call(Ty::Int, d) {
                    let g = self.guard();
                    self.let_val(out, Ty::Int, Val::int(format!("{}{g}", v.code)), 0.0);
                }
            }
            14 => self.if_stmt(out, d),
            _ => {
                let (v, sum) = self.closure_lit(ClosK::Unit, d.min(2));
                let id = self.let_val(out, Ty::FnUnit, v, 0.1);
                self.vars[id].sum = Some(sum);
            }
        }
    }

    /// Calls a `fn() -> Unit` callback directly, through helpers, or under an extern.
    fn callback_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let Some((f, sum, literal)) = self.fn_value_kind(Ty::FnUnit, d.min(2)) else {
            return;
        };
        self.apply_summary(&sum, &[]);
        let g = self.guard();
        match self.rng.below(7) {
            0 => {
                if literal {
                    out.push(format!("run_cb({}){g};", f.code));
                    self.need("run_cb");
                } else {
                    out.push(format!("{}(){g};", f.code));
                }
            }
            k @ 1..=4 => {
                let cb = ["run_cb", "run_cb_s", "tok_cb", "tok_cb_raw"][k - 1];
                self.need(cb);
                out.push(format!("{cb}({}){g};", f.code));
            }
            _ => {
                let ext = self.rng.pick(&["call_c", "call_cu"]);
                self.need(ext);
                let a = self.fresh("a");
                let body = if literal {
                    format!("let cb = {}; cb(); {a}", f.code)
                } else {
                    format!("{}(); {a}", f.code)
                };
                self.bind_int(
                    out,
                    "x",
                    format!("{ext}(1, |{a}: Int| -> Int {{ {body} }}){g}"),
                );
            }
        }
    }

    fn with_catch(&mut self, out: &mut Vec<String>, d: u32) {
        let h = self.fresh("Catch");
        let value = self.chance(0.4);
        let ret = if value {
            self.lit().code
        } else {
            "()".to_string()
        };
        let fin = if self.chance(0.3) {
            format!(" finally {{ event(\"fin_{h}\") }}")
        } else {
            String::new()
        };
        self.items.push(format!(
            "handler {h} for Throw {{ raise throw(m: Str) {{ event(\"{h}\"); {ret} }}{fin} }}"
        ));
        let c = self.fresh("c");
        let o = self.open_with(format!("with {c} = {h}"));
        self.declare(c, Ty::Cap(CapK::Throw), Deps::new());
        let (stmts, tail) = self.sub_block(d, value.then_some(Ty::Int));
        self.close_with(o, stmts, tail.map(|(_, v)| v.code), out);
    }

    /// Opens `with … { … }`: guards for outer obligations, a fresh guard scope and scope.
    fn open_with(&mut self, header: String) -> Open {
        let g = self.guard();
        let floor = self.enter_guard_scope();
        self.push_scope();
        Open { header, g, floor }
    }

    /// Closes `o` with `body` (consuming what it declared) as a statement, or with an `Int`
    /// `tail` bound to a fresh local.
    fn close_with(
        &mut self,
        o: Open,
        mut body: Vec<String>,
        tail: Option<String>,
        out: &mut Vec<String>,
    ) {
        let mut sink = Vec::new();
        self.close_scope(&mut sink);
        body.extend(sink);
        self.guard_floor = o.floor;
        let Open { header, g, .. } = o;
        match tail {
            Some(t) => {
                let body = render_block(&body, Some(&t));
                self.let_val(out, Ty::Int, Val::int(format!("{header} {body}{g}")), 0.0);
            }
            None => out.push(format!("{header} {}{g};", render_block(&body, None))),
        }
    }

    fn with_park(&mut self, out: &mut Vec<String>, d: u32) {
        let lin_op = self.chance(0.35);
        let (eff, op) = if lin_op {
            ("LPark", "lpark")
        } else {
            ("Park", "park")
        };
        self.need(eff);
        let linear = lin_op || self.chance(0.3);
        let kind = if linear { "linear" } else { "once" };
        let h = self.fresh("H");
        let p = self.fresh("p");
        let ext_q = self.pick_var(|g, id| g.vars[id].ty == Ty::Queue);
        let variant = if self.chance(self.sloppy * 0.5) {
            5
        } else {
            self.rng.below(if ext_q.is_some() { 5 } else { 4 })
        };
        let (item, header) = match variant {
            0 => (
                format!(
                    "handler {h} for {eff} {{ {kind} {op}() cont k {{ event(\"{h}\"); resume k(()) }} }}"
                ),
                format!("with {p} = {h}"),
            ),
            1 if !linear => (
                if self.chance(0.5) {
                    format!("handler {h} for {eff} {{ once {op}() cont k {{ cancel k }} }}")
                } else {
                    format!(
                        "handler {h} for {eff} {{ once {op}() cont k {{ if coin() {{ cancel k }} else {{ event(\"{h}\"); resume k(()) }} }} }}"
                    )
                },
                format!("with {p} = {h}"),
            ),
            // Sloppy: the continuation is dropped without resuming or cancelling it.
            5 => (
                format!("handler {h} for {eff} {{ {kind} {op}() cont k {{ discard k }} }}"),
                format!("with {p} = {h}"),
            ),
            // The outer queue holds `once` continuations.
            4 if !linear => {
                let q = ext_q.expect("queue");
                let qn = self.use_var(q);
                let fin = if self.chance(0.5) {
                    " finally { let j = pop(self.q); resume j(()) }"
                } else {
                    ""
                };
                (
                    format!(
                        "handler {h}(q: &mut Queue[Unit, once]) for {eff} {{ {kind} {op}() cont k {{ push(self.q, k) }}{fin} }}"
                    ),
                    format!("with {p} = {h}(&mut {qn})"),
                )
            }
            _ => {
                let throw_cap = if self.chance(0.25) {
                    self.cap(CapK::Throw)
                } else {
                    None
                };
                let mut fin = Vec::new();
                if self.chance(0.3) {
                    fin.push("event(\"fin\");".to_string());
                }
                if throw_cap.is_some() {
                    self.need("throw_if");
                    fin.push(format!("throw_if[ft]({});", self.rng.pick(&["1", "5"])));
                }
                let pops = self.rng.pick(&[0, 1, 1, 1, 2, 2]);
                for j in 0..pops {
                    if !linear && self.chance(0.3) {
                        let c = if self.chance(0.5) { "coin()" } else { "true" };
                        fin.push(format!(
                            "let j{j} = pop(self.q); if {c} {{ cancel j{j} }} else {{ resume j{j}(()) }};"
                        ));
                    } else {
                        fin.push(format!("let j{j} = pop(self.q); resume j{j}(());"));
                    }
                }
                fin.push("drop_empty(self.q)".into());
                let (caps_decl, caps_arg) = match &throw_cap {
                    Some(c) => ("[ft: Throw]".to_string(), format!("[{c}]")),
                    None => (String::new(), String::new()),
                };
                (
                    format!(
                        "handler {h}{caps_decl}(q: Queue[Unit, {kind}]) for {eff} {{\n    {kind} {op}() cont k {{ event(\"{h}\"); push(self.q, k) }}\n    finally {{ {} }}\n}}",
                        fin.join(" ")
                    ),
                    format!("with {p} = {h}{caps_arg}(queue())"),
                )
            }
        };
        self.items.push(item);
        let o = self.open_with(header);
        let k = if lin_op { CapK::LPark } else { CapK::Park };
        let pid = self.declare(p, Ty::Cap(k), Deps::new());
        let (mut stmts, _) = self.sub_block(d, None);
        // Make sure the handler is exercised at least once.
        if !self.vars[pid].performed {
            let pn = self.vars[pid].name.clone();
            let gg = self.guard();
            stmts.insert(0, format!("{pn}.{op}(){gg};"));
        }
        self.close_with(o, stmts, None, out);
    }

    /// A fallible allocator over the heap that fails on a `coin()`: every allocation through
    /// it is an A edge to its `with`.
    fn with_pool(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(up) = self.cap(CapK::Alloc) else {
            return self.with_catch(out, d);
        };
        let h = self.fresh("Pool");
        let value = self.chance(0.4);
        let ret = if value {
            self.lit().code
        } else {
            "()".to_string()
        };
        self.items.push(format!(
            "handler {h}[up: Alloc] for Alloc region up {{ fallible alloc(l: Layout) {{ if coin() {{ abort({ret}) }} else {{ up.alloc(l) }} }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        let a = self.fresh("a");
        let o = self.open_with(format!("with {a} = {h}[{up}]"));
        self.declare(a.clone(), Ty::Cap(CapK::Alloc), Deps::new());
        let gg = self.guard();
        let (mut stmts, tail) = self.sub_block(d, value.then_some(Ty::Int));
        stmts.insert(0, format!("alloc_raw<Int>[{a}](1usize){gg};"));
        self.close_with(o, stmts, tail.map(|(_, v)| v.code), out);
    }

    /// `with_cap_block` for a handler holding no borrows, with no fixed opening statements.
    fn with_simple(
        &mut self,
        out: &mut Vec<String>,
        d: u32,
        handler: String,
        k: CapK,
        value: bool,
    ) {
        let cap = self.cap_name(k);
        let w = WithCap {
            cap,
            handler,
            k,
            value,
            deps: Deps::new(),
            pre: Vec::new(),
        };
        self.with_cap_block(out, d, w);
    }

    /// A fresh binder name for a capability of kind `k`.
    fn cap_name(&mut self, k: CapK) -> String {
        self.fresh(match k {
            CapK::Io => "io",
            CapK::Tasks => "ex",
            CapK::Panic => "pn",
            CapK::Fs => "fs",
            _ => "c",
        })
    }

    /// `with c = <handler> { pre; … }` binding capability `c` of kind `k` (whose handler
    /// holds borrows from `deps`) for the body; an `Int`-valued `with` if `value`.
    fn with_cap_block(&mut self, out: &mut Vec<String>, d: u32, w: WithCap) {
        let WithCap {
            cap: c,
            handler,
            k,
            value,
            deps,
            pre,
        } = w;
        let o = self.open_with(format!("with {c} = {handler}"));
        self.declare(c, Ty::Cap(k), deps);
        let mut first = pre;
        if self.chance(0.7) {
            let arm = match k {
                CapK::Io => EffArm::Io,
                CapK::Tasks => EffArm::Task,
                CapK::Throw => EffArm::Throw,
                CapK::Panic => EffArm::Fail,
                CapK::Fx => EffArm::Fx,
                CapK::Rd => EffArm::Rd,
                CapK::Get => EffArm::Get,
                CapK::Hold => EffArm::Hold,
                CapK::Boom => EffArm::Boom,
                CapK::Fs => EffArm::Fs,
                CapK::Park
                | CapK::LPark
                | CapK::Alloc
                | CapK::Free
                | CapK::Signal
                | CapK::Process
                | CapK::Threads
                | CapK::Reactor
                | CapK::Lock
                | CapK::Mv
                | CapK::Sh => unreachable!("no `with` binds a {k:?} capability"),
            };
            self.effect_op_arm(&mut first, d.max(1), arm);
        }
        let (stmts, tail) = self.sub_block(d, value.then_some(Ty::Int));
        first.extend(stmts);
        self.close_with(o, first, tail.map(|(_, v)| v.code), out);
    }

    /// `Rc` and `Arc`, executors (migrating or not), task executors (one task spawning from a
    /// generic `T: copy` helper), `shield` (R-Spawn, R-Migrate, R-TypeBound).
    fn concurrency_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(9) {
            0 => {
                self.let_expr(out, Ty::Rc, d);
            }
            1 => {
                self.let_expr(out, Ty::Arc, d);
            }
            2 | 3 if d > 0 => {
                let h = match self.rng.below(3) {
                    0 => "WorkStealing",
                    1 => "LocalExecutor",
                    _ => {
                        self.need("Hop");
                        "Hop"
                    }
                };
                let value = self.chance(0.4);
                self.with_simple(out, d - 1, h.into(), CapK::Io, value);
            }
            4 | 5 if d > 0 && self.chance(0.25) => self.copy_spawn_stmt(out),
            4 | 5 if d > 0 => {
                let Some(w) = self.cap(CapK::Alloc).and_then(|al| self.texec(&al)) else {
                    return;
                };
                let value = self.chance(0.4);
                self.with_simple(out, d - 1, w, CapK::Tasks, value);
            }
            6 if d > 0 => {
                let (stmts, _) = self.sub_block(d - 1, None);
                out.push(format!("shield {};", render_block(&stmts, None)));
            }
            _ => self.effect_op(out, d),
        }
    }

    /// `realtime` callbacks (R-Residual, R-BoundSupply).
    fn realtime_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        if self.chance(0.25) {
            return self.effect_op(out, d);
        }
        let (Some(at), Some(pr)) = (self.cap(CapK::Signal), self.cap(CapK::Process)) else {
            return;
        };
        let v = self.simple_int();
        let g = self.guard();
        // The root `Panic` handler's clause row exceeds `realtime` (R-BoundSupply).
        let call = match self.rng.pick(&[0, 1, 1, 2, 2]) {
            0 => {
                self.need("rt_cb");
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                format!("rt_cb[{at}, {pn}]({})", v.code)
            }
            1 => {
                self.need("rt_cb");
                format!(
                    "with pf = RtFailsafe[{at}, {pr}] {{ rt_cb[{at}, pf]({}) }}",
                    v.code
                )
            }
            _ => {
                self.need("rt_alloc");
                format!("rt_alloc[{at}]({})", v.code)
            }
        };
        self.let_val(out, Ty::Int, Val::int(format!("{call}{g}")), 0.0);
    }

    // ------------------------------------------------------------ control and handler state

    /// Loops, user effects with stateful handlers, terminal handlers, `discard`, `fix` values,
    /// tracked owners moved into calls and fields, and drop glue taking capabilities.
    fn ext_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(18) {
            0 | 1 => self.loop_stmt(out, d, false),
            // The `with` productions below need depth for their body.
            2..=10 if d == 0 => self.effect_op(out, d),
            2 => self.with_fx(out, d),
            3 | 4 => self.with_rd(out, d),
            5 => self.with_get(out, d),
            6 => self.with_hold(out, d),
            7 => self.with_boom(out, d),
            8 | 9 => self.with_fs(out, d),
            10 => self.with_terminal(out, d),
            11 => self.discard_stmt(out, d),
            12 => {
                self.let_expr(out, Ty::Pin, d);
            }
            13 => self.tracked_move(out, d),
            15 | 16 => self.exit_stmt(out),
            _ => self.effect_op(out, d),
        }
    }

    /// `with c = H { if true { loop { …; exit } } else { … } }`: the loop ends by an abort,
    /// either a raise (`c.throw`) or a fallible clause's `abort` once a counter passes a bound.
    /// With `tail`, the body ends in a linear or box value, dropped every iteration
    /// (R-loop-body-tail-linear, R-loop-body-tail-box).
    fn loop_stmt(&mut self, out: &mut Vec<String>, d: u32, tail: bool) {
        if d == 0 || self.loops >= 2 {
            return self.effect_op(out, d);
        }
        // The counter is invisible to the model so nothing else can reset it.
        let i = self.fresh("i");
        out.push(format!("let {i} = 0;"));
        if self.chance(0.2) {
            self.need("Tok");
            let t = self.fresh("t");
            out.push(format!("let {t} = Tok {{ n: 0 }};\nfinish({t});"));
            let id = self.declare(t, Ty::Tok, Deps::new());
            self.vars[id].st = St::Moved;
        }
        let bound = self.rng.pick(&[1, 2, 3]);
        let fx = self.chance(0.5);
        let h = self.fresh(match (fx, tail) {
            (true, false) => "Lp",
            (false, false) => "Brk",
            (true, true) => "TailLp",
            (false, true) => "TailBrk",
        });
        // Exclusive tokens are thread-affine (R-ShareCap): keep both shapes.
        let sh = if self.chance(0.7) { " shared" } else { "" };
        if fx {
            self.need("Fx");
            self.items.push(format!(
                "handler {h} for Fx{sh} {{ fallible fx(x: Int) {{ if x > {bound} {{ abort(x) }} else {{ x +% 1 }} }} }}"
            ));
        } else {
            self.items.push(throw_handler(&h, sh));
        }
        let c = self.fresh("c");
        let o = self.open_with(format!("with {c} = {h}"));
        let k = if fx { CapK::Fx } else { CapK::Throw };
        self.declare(c.clone(), Ty::Cap(k), Deps::new());
        let saved = (self.loop_floor, self.loops);
        if !self.chance(self.sloppy) {
            self.loop_floor = self.vars.len();
        }
        self.loops += 1;
        self.push_scope();
        let mut body = Vec::new();
        // Re-initialise an outer linear value moved earlier, inside the loop.
        if self.chance(0.4)
            && let Some(t) = self
                .visible()
                .into_iter()
                .find(|&id| self.vars[id].ty == Ty::Tok && self.vars[id].st == St::Moved)
        {
            let n = self.use_var(t);
            body.push(format!("{n} = Tok {{ n: {i} }};"));
            if !self.chance(self.sloppy) {
                body.push(format!("finish({n});"));
            }
        }
        for _ in 0..1 + self.rng.below(3) {
            self.stmt(&mut body, d - 1);
        }
        self.close_scope(&mut body);
        let gx = self.guard();
        body.push(if fx {
            format!("{i} = {c}.fx({i}){gx};")
        } else {
            format!("{i} = {i} +% 1;\nif {i} > {bound} {{ {c}.throw(\"brk\") }} else {{ () }}{gx};")
        });
        (self.loop_floor, self.loops) = saved;
        let tail = if !tail {
            None
        } else if self.chance(0.5)
            && let Some(al) = self.cap(CapK::Alloc)
        {
            self.need("N");
            Some(format!("new[{al}] N {{ x: {i} }}"))
        } else {
            self.need("Tok");
            Some(format!("Tok {{ n: {i} }}"))
        };
        let lp = format!("loop {}", render_block(&body, tail.as_deref()));
        let other = if fx { "0" } else { "()" };
        // A `with` whose body is `!` makes its clause type `!` too; the `if` gives it a type.
        let inner = if self.chance(0.95) {
            format!(
                "if true {} else {{ {other} }}",
                render_block(&[], Some(&lp))
            )
        } else {
            lp
        };
        // `fx` loops are `Int`-valued.
        let (body, tail) = if fx {
            (Vec::new(), Some(inner))
        } else {
            (vec![inner], None)
        };
        self.close_with(o, body, tail, out);
    }

    /// A fallible handler whose clause aborts, with clause-local values or from a closure.
    fn with_fx(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Fx");
        let h = self.fresh("Fxh");
        let value = self.chance(0.7);
        let av = if value {
            self.rng.pick(&["0", "x", "7"])
        } else {
            "()"
        };
        let c = self.rng.pick(&["coin()", "x > 2", "x > 5", "coin()"]);
        let ill = self.chance(self.sloppy);
        let clause = match self.rng.below(7) {
            0 => "tail fx(x: Int) { x +% 1 }".to_string(),
            1 | 2 => {
                format!("fallible fx(x: Int) {{ if {c} {{ abort({av}) }} else {{ x +% 1 }} }}")
            }
            3 => {
                self.need("G");
                let keep = if ill { "" } else { "destroy g; " };
                format!(
                    "fallible fx(x: Int) {{ let g = G {{ n: x }}; if {c} {{ {keep}abort({av}) }} else {{ destroy g; x +% 1 }} }}"
                )
            }
            4 | 5 => {
                self.need("Tok");
                let keep = if ill { "" } else { "finish(t); " };
                format!(
                    "fallible fx(x: Int) {{ let t = Tok {{ n: x }}; if {c} {{ {keep}abort({av}) }} else {{ finish(t); x }} }}"
                )
            }
            _ => format!(
                "fallible fx(x: Int) {{ let f = || -> Int {{ if {c} {{ abort({av}) }} else {{ x +% 1 }} }}; f() }}"
            ),
        };
        self.items
            .push(format!("handler {h} for Fx {{ {clause} }}"));
        self.with_simple(out, d - 1, h, CapK::Fx, value);
    }

    /// A handler whose fields hold a borrow and, optionally, a destruct value, a box, a
    /// tracked owner, a queue or a plain struct; its ops take `&Int`/`&mut Int` and return
    /// `&Int`; `finally` consumes the fields that need it.
    fn with_rd(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Rd");
        let h = self.fresh("Rdh");
        let r = self.reference(d - 1);
        let deps = r.deps.clone();
        let mut fields = vec!["r: &Int".to_string()];
        let mut args = vec![r.code];
        let mut reads = vec!["*self.r"];
        let mut owned_ref = Vec::new();
        let mut fin = Vec::new();
        let (mut caps_decl, mut caps_arg) = (String::new(), String::new());
        if self.chance(0.3) {
            self.need("G");
            let arg = match self.pick_var(|g, id| g.vars[id].ty == Ty::Guard && g.movable(id)) {
                Some(x) if self.chance(0.5) => self.move_var(x),
                _ => format!("G {{ n: {} }}", self.simple_int().code),
            };
            fields.push("g: G".into());
            args.push(arg);
            reads.push("self.g.n");
            owned_ref.push("&self.g.n");
            if !self.chance(self.sloppy) {
                fin.push("let g = self.g; destroy g;");
            }
        }
        if !self.in_helper
            && self.chance(0.25)
            && let Some(fr) = self.cap(CapK::Free)
        {
            self.need("N");
            let moved = self
                .pick_var(|g, id| g.vars[id].ty == Ty::BoxN(0) && g.movable(id))
                .filter(|_| self.chance(0.5));
            let arg = match moved {
                Some(x) => Some(self.move_var(x)),
                None => self
                    .cap(CapK::Alloc)
                    .map(|al| format!("new[{al}] N {{ x: {} }}", self.simple_int().code)),
            };
            if let Some(arg) = arg {
                fields.push("b: Box[_] N".into());
                args.push(arg);
                reads.push("self.b.x");
                if !self.chance(self.sloppy) {
                    fin.push("let b = self.b; destroy b;");
                }
                caps_decl = "[f: Free]".into();
                caps_arg = format!("[{fr}]");
            }
        }
        if self.chance(0.25) {
            let moved = self
                .pick_var(|g, id| {
                    matches!(g.vars[id].ty, Ty::Owner(r) if g.regions[r].tracked && g.regions[r].active == 0)
                        && g.movable(id)
                })
                .filter(|_| self.chance(0.5));
            let arg = match moved {
                Some(x) => {
                    let Ty::Owner(r) = self.vars[x].ty else {
                        unreachable!()
                    };
                    // The handler's `finally` releases it.
                    self.regions[r].alive = false;
                    Some(self.move_var(x))
                }
                None => (self.arena_alloc()).map(|al| format!("tracked_arena[{al}]()")),
            };
            if let Some(arg) = arg {
                fields.push("t: Tracked".into());
                args.push(arg);
                if !self.chance(self.sloppy) {
                    fin.push("let t = self.t; destroy t;");
                }
            }
        }
        if self.chance(0.2) {
            let arg = match self.pick_var(|g, id| g.vars[id].ty == Ty::Queue && g.movable(id)) {
                Some(x) if self.chance(0.5) => self.move_var(x),
                _ => "queue()".into(),
            };
            fields.push("q: Queue[Unit, once]".into());
            args.push(arg);
            if !self.chance(self.sloppy) {
                fin.push("drop_empty(self.q);");
            }
        }
        if self.chance(0.25) {
            self.need("N");
            fields.push("n: N".into());
            args.push(format!("N {{ x: {} }}", self.simple_int().code));
            reads.push("self.n.x");
            owned_ref.push("&self.n.x");
        }
        let read = self.rng.pick(&reads);
        // Sloppy: the op result borrows the handler's own state.
        let own =
            (!owned_ref.is_empty() && self.chance(self.sloppy)).then(|| self.rng.pick(&owned_ref));
        let peek = own.unwrap_or("self.r");
        let bump = self
            .rng
            .pick(&["*x = *x +% 1;", "*x = *self.r;", "*x = *x +% *self.r;"]);
        let fin = if fin.is_empty() {
            String::new()
        } else {
            format!(" finally {{ {} }}", fin.join(" "))
        };
        self.items.push(format!(
            "handler {h}{caps_decl}({}) for Rd {{\n    tail rd(x: &Int) {{ *x +% {read} }}\n    tail peek() {{ {peek} }}\n    tail bump(x: &mut Int) {{ {bump} }}\n   {fin}\n}}",
            fields.join(", ")
        ));
        let handler = format!("{h}{caps_arg}({})", args.join(", "));
        if own.is_some() && self.chance(0.5) {
            // The op result outlives the `with` whose handler state it borrows.
            let (p, x) = (self.fresh("p"), self.fresh("x"));
            out.push(format!("let {p} = with c = {handler} {{ c.peek() }};"));
            self.let_int(out, x, format!("*{p}"));
            return;
        }
        let value = self.chance(0.4);
        let cap = self.cap_name(CapK::Rd);
        self.with_cap_block(
            out,
            d - 1,
            WithCap {
                cap,
                handler,
                k: CapK::Rd,
                value,
                deps,
                pre: Vec::new(),
            },
        );
    }

    /// A `once`/`linear` op returning `Int`, resumed in the clause or, parked in a queue,
    /// from `finally`.
    fn with_get(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Get");
        let h = self.fresh("Geth");
        let value = self.chance(0.4);
        let mut lit = self.lit().code;
        let c = self.cap_name(CapK::Get);
        let mut pre = Vec::new();
        let (item, header) = match self.rng.below(if value { 2 } else { 5 }) {
            0 => (
                format!("handler {h} for Get {{ once get() cont k {{ resume k({lit}) }} }}"),
                h,
            ),
            1 => (
                format!(
                    "handler {h} for Get {{ linear get() cont k {{ event(\"{h}\"); resume k({lit}) }} }}"
                ),
                h,
            ),
            2 => (
                format!(
                    "handler {h} for Get {{ once get() cont k {{ if coin() {{ cancel k }} else {{ resume k({lit}) }} }} }}"
                ),
                h,
            ),
            _ => {
                // Sloppy: resuming an `Int` continuation with `()`, whose result is used.
                if self.chance(self.sloppy) {
                    let (n, m) = (self.fresh("n"), self.fresh("m"));
                    pre = vec![
                        format!("let {n} = {c}.get();"),
                        format!("let {m} = {n} +% 1;"),
                    ];
                    "()".clone_into(&mut lit);
                }
                (
                    format!(
                        "handler {h}(q: Queue[Int, once]) for Get {{\n    once get() cont k {{ push(self.q, k) }}\n    finally {{ let k = pop(self.q); resume k({lit}); drop_empty(self.q) }}\n}}"
                    ),
                    format!("{h}(queue())"),
                )
            }
        };
        self.items.push(item);
        let w = WithCap {
            cap: c,
            handler: header,
            k: CapK::Get,
            value,
            deps: Deps::new(),
            pre,
        };
        self.with_cap_block(out, d - 1, w);
    }

    /// A suspending op with a borrow parameter; sloppy clauses read it after `resume`/`cancel`.
    fn with_hold(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Hold");
        let h = self.fresh("Holdh");
        let value = self.chance(0.4);
        let c = self.cap_name(CapK::Hold);
        let mut pre = Vec::new();
        let clause = if self.chance(self.sloppy) {
            // The parameter borrows a body local that is gone after `resume`/`cancel`.
            let (z, y) = (self.fresh("z"), self.fresh("y"));
            pre = vec![
                format!("let {z} = 5;"),
                format!("let {y} = {c}.hold(&{z});"),
            ];
            match (value, self.chance(0.5)) {
                (_, true) => {
                    "once hold(x: &Int) cont k { let r = resume k(1); let v = *x; event(\"late\"); r }"
                }
                (true, false) => "once hold(x: &Int) cont k { cancel k; *x }",
                (false, false) => "once hold(x: &Int) cont k { cancel k; let v = *x; () }",
            }
        } else {
            self.rng.pick(&[
                "once hold(x: &Int) cont k { let v = *x; resume k(v) }",
                "linear hold(x: &Int) cont k { let v = *x +% 1; resume k(v) }",
            ])
        };
        self.items
            .push(format!("handler {h} for Hold {{ {clause} }}"));
        let w = WithCap {
            cap: c,
            handler: h,
            k: CapK::Hold,
            value,
            deps: Deps::new(),
            pre,
        };
        self.with_cap_block(out, d - 1, w);
    }

    /// A `raise` op with a borrow parameter; the clause runs after the body unwound.
    fn with_boom(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Boom");
        let h = self.fresh("Boomh");
        let value = self.chance(0.5);
        let c = self.cap_name(CapK::Boom);
        let mut pre = Vec::new();
        // A sloppy clause reads its borrowed parameter after the body unwound.
        let reads = self.chance(self.sloppy);
        let clause = match (value, reads) {
            (true, true) => "raise boom(x: &Int) { *x }".to_string(),
            (false, true) => "raise boom(x: &Int) { let v = *x; () }".to_string(),
            (true, false) => format!("raise boom(x: &Int) {{ event(\"{h}\"); 3 }}"),
            (false, false) => format!("raise boom(x: &Int) {{ event(\"{h}\"); () }}"),
        };
        if reads {
            // The clause runs after the body local the parameter borrows is gone.
            let z = self.fresh("z");
            pre = vec![
                format!("let {z} = 5;"),
                format!("if true {{ {c}.boom(&{z}) }} else {{ () }};"),
            ];
        }
        self.items
            .push(format!("handler {h} for Boom {{ {clause} }}"));
        let w = WithCap {
            cap: c,
            handler: h,
            k: CapK::Boom,
            value,
            deps: Deps::new(),
            pre,
        };
        self.with_cap_block(out, d - 1, w);
    }

    /// A `terminal` handler for `Panic` or `Throw` (`raise` → `terminal`); sloppy clauses
    /// can return (R-Conform).
    fn with_terminal(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(pr) = self.cap(CapK::Process) else {
            return self.effect_op(out, d);
        };
        let h = self.fresh("Quiet");
        let body = if self.chance(self.sloppy) {
            format!("event(\"{h}\")")
        } else {
            format!("event(\"{h}\"); x.abort()")
        };
        let k = if self.chance(0.5) {
            self.items.push(format!(
                "handler {h}[x: Process] for Panic {{ terminal panic(m: Str) {{ {body} }} }}"
            ));
            CapK::Panic
        } else {
            self.items.push(format!(
                "handler {h}[x: Process] for Throw {{ terminal throw(m: Str) {{ {body} }} }}"
            ));
            CapK::Throw
        };
        let value = self.chance(0.4);
        self.with_simple(out, d - 1, format!("{h}[{pr}]"), k, value);
    }

    /// An `Fs` handler: `File`s (drop glue taking `Fs`) destroyed directly or through a tracked
    /// arena.
    fn with_fs(&mut self, out: &mut Vec<String>, d: u32) {
        if d == 0 {
            return self.effect_op(out, d);
        }
        self.need("Fs");
        let h = self.fs_log_handler();
        let value = self.chance(0.3);
        self.with_simple(out, d - 1, h, CapK::Fs, value);
    }

    /// Uses a `File` (whose drop glue performs `fs.close`) with capability `fs`.
    fn file_use(&mut self, out: &mut Vec<String>, fs: &str) {
        self.need("File");
        let v = self.simple_int().code;
        match self.rng.below(4) {
            0 => {
                let f = self.fresh("f");
                out.push(format!("let {f} = File {{ fd: {v} }};"));
                out.push(format!("destroy[{fs}] {f};"));
            }
            _ => {
                let Some(al) = self.arena_alloc() else {
                    return;
                };
                let tr = self.fresh("tr");
                let rf = self.fresh("rf");
                out.push(format!("let {tr} = tracked_arena[{al}]();"));
                let reg = format!("let {rf} = alloc_ref({tr}, File {{ fd: {v} }});");
                match self.rng.below(4) {
                    0 => out.extend([reg, format!("destroy[{fs}] {tr};")]),
                    1 => {
                        let t2 = self.fresh("tr");
                        out.extend([
                            reg,
                            format!("let {t2} = {tr};"),
                            format!("destroy[{fs}] {t2};"),
                        ]);
                    }
                    2 => {
                        self.need("rel_fs");
                        out.extend([reg, format!("rel_fs[{fs}]({tr});")]);
                    }
                    // Sloppy: the owner moves somewhere that cannot supply `Fs` (R-DropRow).
                    _ if self.chance(self.sloppy) => {
                        out.push(reg);
                        self.release_tracked(out, &tr);
                    }
                    _ => {
                        // The registration happens inside a closure.
                        let cl = self.fresh("cl");
                        out.push(format!("let {cl} = || -> Unit {{ {reg} () }};"));
                        out.push(format!("{cl}();"));
                        out.push(format!("destroy[{fs}] {tr};"));
                    }
                }
            }
        }
    }

    /// A fresh `FsLog` handler for `Fs`, exclusive or `shared`: its name.
    fn fs_log_handler(&mut self) -> String {
        let h = self.fresh("FsLog");
        let sh = if self.chance(0.7) { " shared" } else { "" };
        self.items.push(fs_log(&h, sh));
        h
    }

    /// `discard` of a value: linear and plain values; sloppy picks ones that need a drop.
    fn discard_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let ill = self.chance(self.sloppy);
        let Some(x) = self.pick_var(|g, id| {
            g.movable(id)
                && match g.vars[id].ty {
                    Ty::Tok | Ty::N | Ty::S(false) | Ty::Rc | Ty::Arc => true,
                    Ty::Guard | Ty::BoxN(_) | Ty::Queue | Ty::Pin => ill,
                    _ => false,
                }
        }) else {
            return self.effect_op(out, d);
        };
        let n = if self.consume_code(x).is_some() {
            self.consume(x);
            self.vars[x].name.clone()
        } else {
            self.move_var(x)
        };
        out.push(format!("discard {n};"));
    }

    /// A tracked owner moved into a function parameter or a struct field, which releases it.
    fn tracked_move(&mut self, out: &mut Vec<String>, d: u32) {
        let found = self.pick_var(|g, id| {
            matches!(g.vars[id].ty, Ty::Owner(r) if g.regions[r].tracked && g.regions[r].active == 0)
                && g.movable(id)
        });
        let x = match found {
            Some(x) => x,
            None => {
                let Some((r, id)) = self.new_owner(out, true) else {
                    return;
                };
                if self.chance(0.7) {
                    self.let_expr(out, Ty::RefG(r), d);
                }
                id
            }
        };
        let Ty::Owner(r) = self.vars[x].ty else {
            unreachable!()
        };
        let n = self.move_var(x);
        self.regions[r].alive = false;
        self.release_tracked(out, &n);
    }

    /// Releases tracked owner `n` by moving it into `rel` or a `TH` field.
    fn release_tracked(&mut self, out: &mut Vec<String>, n: &str) {
        if self.chance(0.5) {
            self.need("rel");
            out.push(format!("rel({n});"));
        } else {
            self.need("TH");
            let th = self.fresh("th");
            out.push(format!("let {th} = TH {{ t: {n} }};"));
            out.push(format!("destroy {th};"));
        }
    }

    /// An `Alloc` capability in scope to declare an arena over: `main`'s `alloc` where visible,
    /// else another (a helper's), else none (a helper without one: `alloc` would be W-Name).
    fn arena_alloc(&mut self) -> Option<String> {
        let root = (self.visible().iter())
            .any(|&id| self.vars[id].name == "alloc" && self.vars[id].ty == Ty::Cap(CapK::Alloc));
        if root {
            return Some("alloc".into());
        }
        self.cap(CapK::Alloc)
    }

    /// Declares a fresh arena (`tracked_arena()` if `tracked`) owner over an `Alloc` in scope
    /// (`arena_alloc`, none without one): its region and local.
    fn new_owner(&mut self, out: &mut Vec<String>, tracked: bool) -> Option<(usize, usize)> {
        let al = self.arena_alloc()?;
        let r = self.regions.len();
        self.regions.push(Region {
            binder: None,
            holder: None,
            alive: true,
            tracked,
            active: 0,
        });
        let ctor = if tracked {
            format!("tracked_arena[{al}]()")
        } else {
            format!("arena[{al}]()")
        };
        let id = self.let_val(out, Ty::Owner(r), Val::int(ctor), 0.0);
        self.regions[r].binder = Some(id);
        self.regions[r].holder = Some(id);
        Some((r, id))
    }

    // ------------------------------------------------------------ programs

    fn program(&mut self) -> String {
        self.push_scope();
        let mut stmts = Vec::new();
        for (n, k, _) in ROOT_CAPS {
            self.declare(n.into(), Ty::Cap(k), Deps::new());
        }
        self.declare("mv".into(), Ty::Cap(CapK::Mv), Deps::new());
        self.push_scope();
        for _ in 0..2 {
            let name = self.fresh("base");
            stmts.push(format!("let {name} = {};", self.lit().code));
            let id = self.declare(name, Ty::Int, Deps::new());
            self.vars[id].pinned = true;
        }
        self.stmt_budget = 10 + self.rng.below(16) as u32;
        let n = 3 + self.rng.below(8);
        for _ in 0..n {
            self.stmt(&mut stmts, 3);
        }
        // Observe some locals at the end: the most likely place for a dangling read.
        let mut res_init = self.simple_int();
        for _ in 0..1 + self.rng.below(4) {
            if let Some(v) = self.observe() {
                res_init.code = format!("{} +% {}", res_init.code, v.code);
                res_init.calls |= v.calls;
            }
        }
        let res = self.fresh("res");
        let res_init = self.guarded(res_init).code;
        stmts.push(format!("let {res} = {res_init};"));
        self.declare(res.clone(), Ty::Int, Deps::new());
        self.close_scope(&mut stmts);
        self.scopes.pop();
        if self.chance(0.25) {
            let key = DECLS[self.rng.below(DECLS.len())].0;
            self.need(key);
        }
        let header = format!(
            "// areas [{}] = {:?}, sloppy {}, flat guards {}\n",
            AREA_NAMES.join(", "),
            self.area_w,
            self.sloppy,
            self.flat_guards
        );
        let mut decls = String::new();
        for d in &self.decls {
            decls.push_str(d.2);
            decls.push('\n');
        }
        for item in &self.items {
            decls.push_str(item);
            decls.push('\n');
        }
        // `align(N)` on some of the struct and enum declarations (`align.rs`): their verdicts
        // stay, their values move.
        let p = self.rng.pick(&[0.0, 0.0, 0.3, 0.7]);
        let src = self.aligned_items(&decls, p);
        // Inline hints on some of its functions and clauses (`inline.rs`): their verdicts and
        // runs stay, their native code's inlining moves.
        let p = self.rng.pick(&[0.0, 0.0, 0.25, 0.6]);
        let mut src = self.hinted_items(&src, p);
        let caps: Vec<String> = (ROOT_CAPS.iter())
            .filter(|&&(_, _, exec)| !exec || self.exec_root)
            .map(|&(n, k, _)| format!("{n}: {}", cap_effect(k)))
            .collect();
        let hint = self.hint(p);
        src.push_str(&format!("{hint}fn main[{}]() -> Int ", caps.join(", ")));
        if let Some(b) = self.main_bound {
            src.push_str(&format!("within {b} "));
        }
        let block = render_block(&stmts, Some(&res));
        if self.mv_root {
            src.push_str(&format!("{{ with mv = WorkStealing {block} }}"));
        } else {
            src.push_str(&block);
        }
        src.push('\n');
        format!("{header}{}{src}", std_uses(&src))
    }
}

/// The std items a generated program names by their Core W import names (the prelude's before
/// decision 2320): each name, its module and its path there.
const STD_IMPORTS: &[(&str, &str, &str)] = &[
    ("Buf", "buf", "Buf"),
    ("buf_with_capacity", "buf", "Buf::with_capacity"),
    ("buf_push", "buf", "Buf::push"),
    ("buf_reserve", "buf", "Buf::reserve"),
    (
        "buf_push_within_capacity",
        "buf",
        "Buf::push_within_capacity",
    ),
    ("buf_try_push", "buf", "Buf::try_push"),
    ("buf_drain", "buf", "Buf::drain"),
    ("buf_pop", "buf", "Buf::pop"),
    ("buf_get", "buf", "Buf::index"),
    ("buf_get_checked", "buf", "Buf::index_checked"),
    ("buf_ref", "buf", "Buf::index_ref"),
    ("buf_ref_checked", "buf", "Buf::index_ref_checked"),
    ("buf_mut", "buf", "Buf::index_mut"),
    ("buf_mut_checked", "buf", "Buf::index_mut_checked"),
    ("buf_replace", "buf", "Buf::replace_at"),
    ("buf_replace_checked", "buf", "Buf::replace_at_checked"),
    ("buf_swap", "buf", "Buf::swap"),
    ("buf_swap_checked", "buf", "Buf::swap_checked"),
    ("buf_insert", "buf", "Buf::insert"),
    ("buf_insert_checked", "buf", "Buf::insert_checked"),
    ("buf_remove", "buf", "Buf::remove"),
    ("buf_remove_checked", "buf", "Buf::remove_checked"),
    ("buf_swap_remove", "buf", "Buf::swap_remove"),
    ("buf_swap_remove_checked", "buf", "Buf::swap_remove_checked"),
    ("buf_truncate", "buf", "Buf::truncate"),
    ("buf_clear", "buf", "Buf::clear"),
    ("buf_slice", "buf", "Buf::slice"),
    ("buf_slice_checked", "buf", "Buf::slice_checked"),
    ("buf_slice_mut", "buf", "Buf::slice_mut"),
    ("buf_slice_mut_checked", "buf", "Buf::slice_mut_checked"),
    ("slice_get", "slice", "index"),
    ("slice_get_checked", "slice", "index_checked"),
    ("slice_ref", "slice", "index_ref"),
    ("slice_ref_checked", "slice", "index_ref_checked"),
    ("slice_ref_mut", "slice", "index_mut"),
    ("slice_ref_mut_checked", "slice", "index_mut_checked"),
    ("slice_replace", "slice", "replace_at"),
    ("slice_replace_checked", "slice", "replace_at_checked"),
    ("slice_sub", "slice", "range"),
    ("slice_sub_checked", "slice", "range_checked"),
    ("slice_sub_mut", "slice", "range_mut"),
    ("slice_sub_mut_checked", "slice", "range_mut_checked"),
    ("OnceCell", "cell", "OnceCell"),
    ("once_new", "cell", "OnceCell::new"),
    ("once_try_set", "cell", "OnceCell::try_set"),
    ("once_set", "cell", "OnceCell::set"),
    ("once_get", "cell", "OnceCell::get"),
    ("bump_alloc", "alloc", "bump_alloc"),
    ("FixedBuffer", "alloc", "FixedBuffer"),
];

/// The `use` lines importing each `STD_IMPORTS` name `src` reads, one per module.
pub fn std_uses(src: &str) -> String {
    let words: std::collections::HashSet<&str> =
        (src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))).collect();
    let mut out = String::new();
    for module in ["alloc", "buf", "cell", "slice"] {
        let items: Vec<String> = (STD_IMPORTS.iter())
            .filter(|&&(n, m, _)| m == module && words.contains(n))
            .map(|&(n, _, path)| match path.rsplit("::").next() {
                Some(last) if last == n => path.to_string(),
                _ => format!("{path} as {n}"),
            })
            .collect();
        if !items.is_empty() {
            out.push_str(&format!("use std::{module}::{{{}}};\n", items.join(", ")));
        }
    }
    out
}

/// An arm of `effect_op` (`EFFECT_ARMS`).
#[derive(Clone, Copy)]
enum EffArm {
    Throw,
    ThrowIf,
    Park,
    LPark,
    /// Calls a `fn() -> Unit` local.
    CallUnit,
    /// A bare `event`.
    Event,
    Io,
    /// A task handed to an `Exec` capability.
    Task,
    /// `Signal` store, `Process` abort or `Panic`.
    Fail,
    /// A task handed to a `TExec` installed for it.
    Fork,
    Fx,
    Rd,
    Get,
    Hold,
    Boom,
    Fs,
    /// A `Sh` ping or an atomic update.
    Shared,
}

/// A `Throw` handler (`sh`: `""` or `" shared"`) whose `raise` clause logs an event and
/// returns `()`.
fn throw_handler(h: &str, sh: &str) -> String {
    format!("handler {h} for Throw{sh} {{ raise throw(m: Str) {{ event(\"{h}\") }} }}")
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ClosK {
    Int,
    Ref,
    Arg,
    Store,
    Unit,
    IntInt,
}

impl ClosK {
    /// The closure kind of function type `ty`.
    fn of(ty: Ty) -> Option<ClosK> {
        Some(match ty {
            Ty::FnInt => ClosK::Int,
            Ty::FnRef => ClosK::Ref,
            Ty::FnArg => ClosK::Arg,
            Ty::FnStore => ClosK::Store,
            Ty::FnUnit => ClosK::Unit,
            _ => return None,
        })
    }
}

/// A `with` installing a handler that binds one capability.
struct WithCap {
    /// The capability binder.
    cap: String,
    /// The handler expression after `=`.
    handler: String,
    k: CapK,
    /// The `with` evaluates to an `Int`.
    value: bool,
    /// What the handler instance borrows (constructor arguments).
    deps: Deps,
    /// Statements opening the body, written for this `cap`.
    pre: Vec<String>,
}

/// A `with` being generated: its header, the guard for what is live outside it, and the
/// guard floor to restore.
struct Open {
    header: String,
    g: String,
    floor: usize,
}

/// Generates one program, every decision drawn from `src`.
pub fn generate<S: Source>(src: S) -> String {
    generate_with_holes(src).0
}

/// `generate`, with which `HOLES` wrote a statement into the program.
pub fn generate_with_holes<S: Source>(src: S) -> (String, Drawn) {
    let mut g = Gen::new(src);
    let src = drop_unused_caps(g.program());
    let drawn = Drawn {
        wrote: g.holes,
        text: g.hole_text,
    };
    (src, drawn)
}

/// The `HOLES` that wrote a statement into a program, and the text each wrote there.
pub struct Drawn {
    pub wrote: [bool; HOLES.len()],
    /// (index into `HOLES`, a statement or item it wrote), in the order written.
    pub text: Vec<(usize, String)>,
}

impl Drawn {
    /// The byte ranges of `src` that `HOLES[i]` wrote: each place its statements and items
    /// occur whole or, for one the rest of the generator rewrote (`aligned_items`,
    /// `drop_unused_caps`, indentation), each place a line of it longer than a common
    /// statement occurs with its `[…]` lists (capabilities, attributes) taken as any text.
    pub fn ranges(&self, src: &str, i: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for (_, t) in self.text.iter().filter(|(h, _)| *h == i) {
            let whole: Vec<_> = src.match_indices(t.as_str()).collect();
            if !whole.is_empty() {
                out.extend(whole.iter().map(|(at, _)| (*at, at + t.len())));
                continue;
            }
            for line in t.lines().map(str::trim).filter(|l| l.len() >= 12) {
                let pieces = outside_brackets(line);
                let Some((first, rest)) = pieces.split_first() else {
                    continue;
                };
                for (at, _) in src.match_indices(first) {
                    let mut end = at + first.len();
                    let found = rest.iter().all(|p| {
                        let k = src[end..].find(p).filter(|&k| k <= 256);
                        k.map(|k| end += k + p.len()).is_some()
                    });
                    if found {
                        out.push((at, end));
                    }
                }
            }
        }
        out
    }
}

/// The text of `line` outside its outermost `[…]` groups, as the pieces between them.
fn outside_brackets(line: &str) -> Vec<&str> {
    let (mut pieces, mut depth, mut from) = (Vec::new(), 0usize, 0);
    for (k, c) in line.char_indices() {
        match c {
            '[' => {
                if depth == 0 && k > from {
                    pieces.push(&line[from..k]);
                }
                depth += 1;
            }
            ']' if depth > 0 => {
                depth -= 1;
                if depth == 0 {
                    from = k + 1;
                }
            }
            _ => {}
        }
    }
    if depth == 0 && from < line.len() {
        pieces.push(&line[from..]);
    }
    pieces
}

/// An `Fs` handler (`sh`: `""` or `" shared"`) whose `close` logs an event.
fn fs_log(h: &str, sh: &str) -> String {
    format!("handler {h} for Fs{sh} {{ tail close(fd: Int) {{ event(\"{h}\") }} }}")
}
