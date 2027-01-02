# Rule examples

One program per rule that `weir check` rejects with that rule alone, and what it prints for the program saved as `example.weir`: what `weir explain <rule>` shows after the rule's statement (`src/rules.rs` embeds this file). Generated from the smallest case of each rule in tests/surface/reject (`tests/spec.rs`); `WEIR_BLESS=1 cargo test --test spec` rewrites it. A rule with no section has no surface case that reports it alone.

## R-AllocNoSuspend

From tests/surface/reject/R-alloc-suspend.weir.

```weir
// Allocator handler cannot suspend.
handler AsyncPool for Alloc in up with io: Io, up: Alloc { fallible fn alloc(l: Layout) { io.readable(); up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
fn main() with Alloc { with io = LocalExecutor { with p = AsyncPool { () } } }
```

```text
error[R-AllocNoSuspend]: `Alloc` clause `alloc` may suspend
 --> example.weir:2:91
  |
2 | ...oc(l: Layout) { io.readable(); up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &...
  |                    ^^^^^^^^^^^^^
  = every allocation site would become a suspension point
```

## R-Bound

From tests/surface/reject/R-const-row.weir.

```weir
// `noisy` needs `Stderr`, which the compile-time root does not supply (it supplies `Alloc` and `Free` over `ct`, and `Panic`)
fn noisy() -> Int with Stderr { write("hi"); 1 }
const N: Int = noisy();
fn main() -> Int { N }
```

```text
error[R-Bound]: the initialiser of `N` uses `Stderr`, which the compile-time root does not supply
 --> example.weir:3:1
  |
3 | const N: Int = noisy();
  | ^^^^^^^^^^^^^^^^^^^^^^^
  = it supplies only `Alloc` and `Free` over `ct`, and `Panic`
```

## R-BoundSupply

From tests/surface/reject/R-bound-root-main-index-panic.weir.

```weir
// An index's implicit `Panic` is `main`'s capability, which the root supplies with its row `{heap, block, io, halt}`.
fn main() -> Int within realtime with Panic { let v = [1, 2, 3]; let i = 5; v[i] }
```

```text
error[R-BoundSupply]: the root supplies `main`'s `Panic` capability `Panic` with clause row {heap,
                      block, io, halt}
 --> example.weir:2:39
  |
2 | fn main() -> Int within realtime with Panic { let v = [1, 2, 3]; let i = 5; v[i] }
  |                                       ^^^^^
  = {heap, block, io} is not within `realtime`
note: `main` runs within `realtime` here
 --> example.weir:2:25
  |
2 | fn main() -> Int within realtime with Panic { let v = [1, 2, 3]; let i = 5; v[i] }
  |                         ^^^^^^^^
```

## R-Canon

From tests/surface/reject/R-interp-spec-no-radix-impl.weir.

```weir
use std::string::{String};
fn main() -> Int with Alloc {
    let s = String::from_fmt(f"<{"ab":x}>");
    destroy s;
    0
}
```

```text
error[R-Canon]: no canonical handler of `std::string::FmtInt<Str>` serves
                `T: canon(std::string::FmtInt)` of `std::string::int_fmt`
 --> example.weir:3:34
  |
3 |     let s = String::from_fmt(f"<{"ab":x}>");
  |                                  ^^^^^^
```

## R-Canonical

From tests/surface/reject/R-canonical-nonlinear.weir.

```weir
// `#[on_abort = ...]` requires a linear struct
#[on_abort = close]
struct File: destruct {} drop { event("close") }
fn close(f: File) { destroy f }
fn main() {}
```

```text
error[R-Canonical]: `#[on_abort = close]` requires a linear type
 --> example.weir:2:1
  |
2 | #[on_abort = close]
  | ^^^^^^^^^^^^^^^^^^^
3 | struct File: destruct {} drop { event("close") }
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = `File` already has a destruction policy
```

## R-Comptime

From tests/surface/reject/R-const-fuel.weir.

```weir
// `loop {}` never ends: the evaluation exhausts the compile-time fuel
const N: Int = loop {};
fn main() -> Int { N }
```

```text
error[R-Comptime]: evaluating `N` exhausts its 10 million units of fuel per `const`
 --> example.weir:2:1
  |
2 | const N: Int = loop {};
  | ^^^^^^^^^^^^^^^^^^^^^^^
  = split the computation over several `const`s, or compute the value at start-up
```

## R-Conform

From tests/surface/reject/R-conform-once-for-tail.weir.

```weir
// A `once` clause is more permissive than the `tail` op it implements (R-Conform).
effect Get { fn get() -> Int; }
handler Lazy for Get { once fn get() cont k { resume k(1) } }
fn main() -> Int { with g = Lazy { g.get() } }
```

```text
error[R-Conform]: `get` is declared `tail`
 --> example.weir:3:24
  |
3 | handler Lazy for Get { once fn get() cont k { resume k(1) } }
  |                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = a `once` clause is more permissive or changes its outcome
```

## R-ContCapture

From tests/surface/reject/R-finally-borrowed-queue-resume.weir.

```weir
// `go(&mut q)` pops a continuation through the borrow and resumes it
use std::sched::{drop_empty, pop, push, queue};

effect Park { once fn park(); }
fn go(q: &mut Queue<Unit, once>) { let k = pop(q); resume k(()) }
handler Sched(mut q: Queue<Unit, once>) for Park {
    once fn park() cont k { push(self.q, k) }
    finally {
        let q = self.q;
        go(&mut q);
        drop_empty(q)
    }
}
fn main() { with s = Sched(queue()) { s.park(); s.park() } }
```

```text
error[R-ContCapture]: continuation `k` is not this code's
 --> example.weir:5:52
  |
5 | fn go(q: &mut Queue<Unit, once>) { let k = pop(q); resume k(()) }
  |                                                    ^^^^^^^^^^^^
  = only a clause or `finally` owns its handler's continuations, and not what crossed an op, call or
    `with` boundary or is reached through a borrow
```

## R-Convert

From tests/surface/reject/R-convert-narrowing-from.weir.

```weir
// `from<S, D>` accepts only lossless conversions; narrowing `u32 -> u8` is rejected
fn main() -> u8 {
    u8::from(42u32)
}
```

```text
error[R-Convert]: `from<u32, u8>` is not lossless on every supported target (`u32` does not fit in
                  `u8`)
 --> example.weir:3:5
  |
3 |     u8::from(42u32)
  |     ^^^^^^^^^^^^^^^
  = use `try_from`, `wrap` or `sat`
```

## R-DropRow

From tests/surface/reject/R-drop-box-free.weir.

```weir
// Destroying `Box<P>` needs free<_>, and a `Free` handler that serves no region does not supply it; `drop_it` has no `Alloc`, which would
struct P: forget { x: Int }
handler NoFree for Free { fn free(p: Mem) { discard p } }
fn drop_it(b: Box<P>) { with NoFree { destroy b } }
fn main() with Alloc { drop_it(new P { x: 1 }) }
```

```text
error[R-DropRow]: destroying `b: Box<P>` frees its storage, which needs a `Free` capability, and
                  none is in scope
 --> example.weir:4:39
  |
4 | fn drop_it(b: Box<P>) { with NoFree { destroy b } }
  |                                       ^^^^^^^^^
  = add `Free` to the row (an `Alloc` includes it)
```

## R-Dyn

From tests/surface/reject/R-dyn-shared-writes-capture.weir.

```weir
fn main() -> Int with Alloc {
    let n = 0;
    let c: Box<dyn Fn() -> Int> = || { n = n +% 1; n };
    c()
}
```

```text
error[R-Dyn]: the boxed closure writes its captures (or calls a captured `dyn mut` box)
 --> example.weir:3:35
  |
3 |     let c: Box<dyn Fn() -> Int> = || { n = n +% 1; n };
  |                                   ^^^^^^^^^^^^^^^^^^^^
  = write `dyn[…] mut` for a closure whose calls write its environment
```

## R-Edge

From tests/surface/reject/R-call-once-abort.weir.

```weir
// A call that passes a `once` capability takes an A edge, and linear `t` is unguarded (R-Call, R-Edge).
struct Tok: linear {}
fn finish(t: Tok) { discard t }
fn wait() with Io { readable() }
fn main() { with LocalExecutor { let t = Tok {}; wait(); finish(t) } }
```

```text
error[R-Edge]: `wait` may abort, and linear value `t: Tok` is live and unguarded
 --> example.weir:5:50
  |
5 | fn main() { with LocalExecutor { let t = Tok {}; wait(); finish(t) } }
  |                                                  ^^^^^^
```

## R-EnsureFact

From tests/surface/reject/R-ensures-return.weir.

```weir
fn pick(n: usize) -> usize ensures result < 8 {
    if n < 8 { n } else { 8 }
}

fn main() -> usize {
    pick(3)
}
```

```text
error[R-EnsureFact]: `8` returns where the function ensures `result < 8`, and no fact here proves it
 --> example.weir:2:27
  |
2 |     if n < 8 { n } else { 8 }
  |                           ^
  = it names only literals, and it is false of them; establish it with a dominating `if`, or return
    a value it bounds
```

## R-EntryFact

From tests/surface/reject/R-entry-fact-array-len-index.weir.

```weir
fn row(g: &[[Int; 3]; 2], i: usize) -> usize {
    g[i].len()
}

fn main() -> usize {
    row(&[[1; 3]; 2], 1)
}
```

```text
error[R-EntryFact]: `g[i]` needs `i < g.len`
 --> example.weir:2:5
  |
2 |     g[i].len()
  |     ^^^^
  = `array_ref` requires `i < a.len` at entry, and no fact here proves it; no fact here names `i`
    beyond its type; establish it with a dominating `if`, write `requires i < 2` on `row` so its
    callers establish it, or call a checked form
help: write `requires i < 2` on `row`
  |
1 | fn row(g: &[[Int; 3]; 2], i: usize) -> usize requires i < 2 {
  |                                              +++++++++++++++
```

## R-Envelope

From tests/surface/reject/R-abort-closure-envelope.weir.

```weir
// `run` calls its callback while a linear value is live, so its envelope has no A; the closure's `abort` is an A edge.
struct Tok: linear { n: Int }
effect E { fallible fn op() -> Int; }
fn run(f: fn() -> Int) -> Int { let t = Tok { n: 1 }; let x = f(); discard t; x }
handler F for E { fallible fn op() { let f = || { abort(5) }; run(f) } }
fn main() -> Int { with F { op() } }
```

```text
error[R-Envelope]: this code may abort, but the callback passed for `f` of `run` promises not to
 --> example.weir:5:63
  |
5 | handler F for E { fallible fn op() { let f = || { abort(5) }; run(f) } }
  |                                                               ^^^^^^
note: this code may abort here
 --> example.weir:5:51
  |
5 | handler F for E { fallible fn op() { let f = || { abort(5) }; run(f) } }
  |                                                   ^^^^^^^^
```

## R-Envelope-Decl

From tests/surface/reject/R-env-decl.weir.

```weir
// A `pub fn` whose callback parameter needs a narrower envelope than `{A, S}` must declare it (R-Envelope-Decl).
effect Db { fn log(m: Str); }
handler DbLog for Db { fn log(m: Str) { event(m) } }
// `Tx` designates no canonical abort consumer: one would guard `tx` implicitly (surface.md §9.6)
struct Tx: linear {}
fn begin() -> Tx with Db { Db.log("begin"); Tx {} }
fn commit(tx: Tx) with Db { Db.log("commit"); discard tx }
fn rollback(tx: Tx) with Db { Db.log("rollback"); discard tx }
fn parse(x: Int) -> Int with t: Throw { if x < 0 { t.throw("bad input") } else { x } }
pub fn with_tx(f: fn(Int) -> Int) -> Int with Db any {
    let tx = begin();
    let r = f(1);
    commit(tx);
    r
}
fn main() -> Int with Panic { with DbLog { with_tx(|x| x + 1) } }
```

```text
error[R-Envelope-Decl]: pub `with_tx` must declare the envelope of `f`
  --> example.weir:10:16
   |
10 | pub fn with_tx(f: fn(Int) -> Int) -> Int with Db any {
   |                ^^^^^^^^^^^^^^^^^
   = its inferred envelope {S} does not include {A, S}
```

## R-Escape

From tests/surface/reject/R-borrow-param-origin.weir.

```weir
// A result borrowing a by-value parameter dangles once the call returns
fn bad(x: Int) -> &Int { &x }
fn main() -> Int { let b = bad(1); *b }
```

```text
error[R-Escape]: the result of `bad` borrows parameter `x`, which ends with the call
 --> example.weir:2:26
  |
2 | fn bad(x: Int) -> &Int { &x }
  |                          ^^
```

## R-ExportType

From tests/surface/reject/R-export-view-of-owned.weir.

```weir
use std::buf::{Buf};

export "C" struct Kept: linear {
    n: i32,
}

struct Bag {
    b: Buf<u8>,
}

export "C" fn all(v: &[Kept]) -> usize {
    v.len()
}

export "C" fn two(v: &mut [Kept; 2]) -> i32 {
    v[0].n
}

export "C" fn one(_p: Ptr<Kept> in foreign) -> Bool {
    true
}

export "C" fn all_push(v: &mut [Bag]) with Alloc {
    for b in v { b.b.push(1) }
}

export "C" fn two_push(v: &mut [Bag; 2]) with Alloc {
    v[0].b.push(1)
}

export "C" fn bufs(v: &[Buf<u8>]) -> usize {
    v.len()
}

fn main() {}
```

```text
error[R-ExportType]: export `all` takes `v: &[Kept]` from C
  --> example.weir:11:22
   |
11 | export "C" fn all(v: &[Kept]) -> usize {
   |                      ^^^^^^^
   = a parameter is an integer, a float, `Bool`, a `&`, `&mut` or `Ptr` to C storage, a view of it,
     which C passes as an address and a length, or a handle, of a `struct` or `enum` declared
     `export "C"` or a `&` or `&mut` of one

error[R-ExportType]: export `two` takes `v: &mut [Kept; 2]` from C
  --> example.weir:15:22
   |
15 | export "C" fn two(v: &mut [Kept; 2]) -> i32 {
   |                      ^^^^^^^^^^^^^^
   = a parameter is an integer, a float, `Bool`, a `&`, `&mut` or `Ptr` to C storage, a view of it,
     which C passes as an address and a length, or a handle, of a `struct` or `enum` declared
     `export "C"` or a `&` or `&mut` of one

error[R-ExportType]: export `one` takes `_p: Ptr<Kept> in foreign` from C
  --> example.weir:19:23
   |
19 | export "C" fn one(_p: Ptr<Kept> in foreign) -> Bool {
   |                       ^^^^^^^^^^^^^^^^^^^^
   = a parameter is an integer, a float, `Bool`, a `&`, `&mut` or `Ptr` to C storage, a view of it,
     which C passes as an address and a length, or a handle, of a `struct` or `enum` declared
     `export "C"` or a `&` or `&mut` of one

error[R-ExportType]: export `all_push` takes `v: &mut [Bag]` from C, which makes the elements of a
                     view or an array, and could end no `Bag`
  --> example.weir:23:27
   |
23 | export "C" fn all_push(v: &mut [Bag]) with Alloc {
   |                           ^^^^^^^^^^

error[R-ExportType]: export `two_push` takes `v: &mut [Bag; 2]` from C, which makes the elements of
                     a view or an array, and could end no `Bag`
  --> example.weir:27:27
   |
27 | export "C" fn two_push(v: &mut [Bag; 2]) with Alloc {
   |                           ^^^^^^^^^^^^^

error[R-ExportType]: export `bufs` takes `v: &[Buf<u8>]` from C, which makes the elements of a view
                     or an array, and could end no `Buf<u8>`
  --> example.weir:31:23
   |
31 | export "C" fn bufs(v: &[Buf<u8>]) -> usize {
   |                       ^^^^^^^^^^
```

## R-FFI-Unwind

From tests/surface/reject/R-abort-closure-extern-c.weir.

```weir
// A closure written in the clause carries its `abort`, which cannot cross a plain "C" frame.
effect E { fallible fn op() -> Int; }
extern "C" fn call(f: fn() -> Int) -> Int { f() }
handler F for E { fallible fn op() { let f = || -> Int { abort(5) }; call(f) } }
fn main() -> Int { with F { op() } }
```

```text
error[R-FFI-Unwind]: callback `f` passed to extern "C" `call` may abort
 --> example.weir:4:70
  |
4 | handler F for E { fallible fn op() { let f = || -> Int { abort(5) }; call(f) } }
  |                                                                      ^^^^^^^
  = an A edge cannot cross a plain "C" frame (declare "C-unwind")
```

## R-Forget

From tests/surface/reject/R-discard-box.weir.

```weir
// `discard` consumes only linear values: a box would leave its storage without free⟨r⟩.
struct P: forget { x: Int }
fn main() -> Int with Alloc { let a = arena(); let b = with a { new P { x: 1 } }; discard b; 1 }
```

```text
error[R-Forget]: `discard` consumes only a linear value
 --> example.weir:3:83
  |
3 | fn main() -> Int with Alloc { let a = arena(); let b = with a { new P { x: 1 } }; discard b; 1 }
  |                                                                                   ^^^^^^^^^
  = `Box<P> in a` is not linear: use `destroy`, or `forget` for a `forget` type
```

## R-FrameAlloc

From tests/surface/reject/R-framealloc-closure-run-as-cleanup.weir.

```weir
effect Y {
    once fn y();
    linear fn z();
}

handler Stop: shared for Y -> Int {
    once fn y() cont k {
        cancel k;
        3
    }
    linear fn z() cont k {
        resume k(())
    }
}

fn helper(f: fn() within edges {S}) with Y {
    y() on_abort { f() }
}

fn main() -> Int {
    with Stop;
    helper(|| z());
    1
}
```

```text
error[R-FrameAlloc]: this body's cleanup may suspend on `Stop` while a clause's `cancel` unwinds it,
                     nesting a second clause frame
  --> example.weir:21:5
   |
21 |     with Stop;
   |     ^^^^^^^^^^
...
24 | }
   | ^
   = `Stop` takes an `Alloc` capability for it
note: the code waiting on this operation is unwound here, while the clause's frame stays live
  --> example.weir:8:9
   |
 8 |         cancel k;
   |         ^^^^^^^^
help: add `Alloc` to the row of `Stop`
   |
 6 | handler Stop: shared for Y -> Int with Alloc {
   |                                  +++++++++++
```

## R-GroundCharge

From tests/surface/reject/R-ground-charge-feature-in-a-limited-function.weir.

```weir
fn f(k: i64) -> Int with Sse42 {
    Int::from(k)
}

limit still = names only {Cpu} ground {};

fn g() -> Int within still with Cpu {
    with HasSse42 { f(4) }
}

fn main() -> Int with Cpu {
    g()
}
```

```text
error[R-GroundCharge]: the residual row of `g` contains `halt`, which `still` excludes
 --> example.weir:8:5
  |
8 |     with HasSse42 { f(4) }
  |     ^^^^^^^^^^^^^^^^^^^^^^
note: `g` runs within `still` here
 --> example.weir:7:22
  |
7 | fn g() -> Int within still with Cpu {
  |                      ^^^^^
```

## R-HandOut

From tests/surface/reject/R-handout-trait-handler-field-precision.weir.

```weir
trait Tr { fn slot(&mut self) -> &mut &Int; }
fn reb<T>(p: &mut T) -> &mut T { p }
handler TH(k: Box<&mut &Int>) for Tr<Int> with Free { fn slot(_s: &mut Int) { reb(*self.k) } finally { let b = self.k; destroy b } }
fn main() -> Int with Alloc, Free { let z = 1; let x = 7; let r = &z; let s = 0; with TH(Box::new(&mut r)) { let q = s.slot(); *q = &x; 0 }; *r }
```

```text
error[R-HandOut]: clause `slot` may hand out what `TH`'s fields borrow, which `slot`'s signature
                  does not admit
 --> example.weir:3:55
  |
3 | ...nt> with Free { fn slot(_s: &mut Int) { reb(*self.k) } finally { let b = self.k; destroy b...
  |                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = a trait effect's op declaring no origins lends only what its borrow-carrying parameters reach
    and, where its row names a lending effect, the state of the capabilities its handler is given
```

## R-Held

From tests/surface/reject/R-held-task-not-cross.weir.

```weir
use std::sched::{slot_done, slot_drop, slot_next, slot_push_ready, slot_take, task};

effect Exec {
    fn spawn(f: held fn());
}

handler Loop(s: Slots<Unit, once>): shared for Exec {
    fn spawn(f: fn()) {
        slot_push_ready(self.s, task(f))
    }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        }
        slot_drop(self.s)
    }
}

fn main() with Alloc {
    with Loop(slots()) {
        spawn(|| event("a"))
    }
}
```

```text
error[R-Held]: `task(f)` is written only in a clause of a `cross` handler, and this one is not
 --> example.weir:9:33
  |
9 |         slot_push_ready(self.s, task(f))
  |                                 ^^^^^^^
  = only a `cross` handler's perform site checks that the task may run on another thread (add
    `cross`)
```

## R-Home

From tests/surface/reject/R-region-shadowed-owner.weir.

```weir
// A shadowing `let a = arena()` is a new region; `l.to = other` stores into the wrong home.
struct P: forget { x: Int }
struct Link: forget { to: Ref<P> }
fn main() -> Int with Alloc {
    let a = arena();
    let first = alloc_ref(a, P { x: 1 });
    let l = alloc_ref(a, Link { to: first });
    { let a = arena(); let other = alloc_ref(a, P { x: 2 }); l.to = other; () };
    l.to.x
}
```

```text
error[R-Home]: field `to: Ref<P> in a#2` is in region `a#2`, but the value's home is `a`
 --> example.weir:8:69
  |
8 |     { let a = arena(); let other = alloc_ref(a, P { x: 2 }); l.to = other; () };
  |                                                                     ^^^^^
  = `a#2` is the region of an inner `a`, which shadows an outer `a`
```

## R-Init

From tests/surface/reject/R-surface-init-read.weir.

```weir
struct S {
    a: i64,
    b: i64,
}

fn main() -> i64 {
    let s: S;
    s.a = 1;
    s.a
}
```

```text
error[R-Init]: `s.a` is read before it is initialised
 --> example.weir:9:5
  |
9 |     s.a
  |     ^^^
```

## R-IntLit

From tests/surface/reject/R-bytes-array-list-range.weir.

```weir
fn main() -> Int {
    let a: [u8; 3] = [1, 2, 300];
    if a[0] == 1u8 { 1 } else { 0 }
}
```

```text
error[R-IntLit]: integer literal `300` is out of range for `u8` (0..=255)
 --> example.weir:2:29
  |
2 |     let a: [u8; 3] = [1, 2, 300];
  |                             ^^^
```

## R-Invariant

From tests/surface/reject/R-surface-invariant-write.weir.

```weir
struct Span: forget copy invariant lo <= hi {
    lo: usize,
    hi: usize,
}

pub fn clobber(s: &mut Span) {
    s.hi = 0;
}

fn main() -> Int {
    0
}
```

```text
error[R-Invariant]: this write may break `Span`'s invariant `lo <= hi`
 --> example.weir:7:5
  |
7 |     s.hi = 0;
  |     ^^^^^^^^
  = the facts here do not entail it
```

## R-Kinds

From tests/surface/reject/R-copy-destruct.weir.

```weir
// `copy` implies `forget`, so `destruct copy` is rejected (R-Kinds).
struct C: destruct copy { x: Int }
fn main() { () }
```

```text
error[R-Kinds]: bitcopy `C` must be `forget` with no drop glue
 --> example.weir:2:1
  |
2 | struct C: destruct copy { x: Int }
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

## R-Linear

From tests/surface/reject/R-discard-unbounded-param.weir.

```weir
fn f<T>(x: T) { discard x }

fn main() { f(1) }
```

```text
error[R-Linear]: `discard` would abandon the continuations `x: T` may hold
 --> example.weir:1:17
  |
1 | fn f<T>(x: T) { discard x }
  |                 ^^^^^^^^^
  = a `Cont` is consumed only by `resume`/`cancel`, a `Queue` only by `drop_empty`
```

## R-Loan

From tests/surface/reject/R-resume-value-state-loan.weir.

```weir
// `p` borrows the state through `peek`'s `resume` value and is live across `h.bump()`
effect Rd { once fn peek() -> &Bool; fn bump(); }
handler H(k: Bool, mut n: Int) for Rd with Panic { once fn peek() cont k { resume k(&self.k) } fn bump() { self.n += 1 } }
fn main() -> Int with Panic { with h = H(true, 1) { let p = h.peek(); h.bump(); if *p { 1 } else { 0 } } }
```

```text
error[R-Loan]: `p` borrows the state of `h`, which this use may enter a clause of while the borrow
               is held
 --> example.weir:4:71
  |
4 | ...t p = h.peek(); h.bump(); if *p { 1 } else { 0 } } }
  |                    ^^^^^^^^
```

## R-Migrate

From tests/surface/reject/R-migrate-closure.weir.

```weir
// A closure's S edge through a `strict` executor keeps the policy at its call (R-Migrate)
fn main() -> Int with Alloc { with io = WorkStealing { let c = rc(1); let w = || { io.readable() }; w(); *c } }
```

```text
error[R-Migrate]: `io.readable` may suspend under the `strict` migrating handler of `io`, and the
                  suspension state holds non-portable `c: Rc<Int> in heap`
 --> example.weir:2:84
  |
2 | ...); let w = || { io.readable() }; w(); *c } }
  |                    ^^^^^^^^^^^^^
```

## R-NoMove

From tests/surface/reject/R-fix-move.weir.

```weir
// A `fix` struct value cannot be moved after it is constructed.
struct Pinned: forget fix { n: Int }
fn main() -> Int { let p = Pinned { n: 1 }; let q = p; q.n }
```

```text
error[R-NoMove]: `p: Pinned` is `fix`; it cannot be moved after construction
 --> example.weir:3:53
  |
3 | fn main() -> Int { let p = Pinned { n: 1 }; let q = p; q.n }
  |                                                     ^
```

## R-NoReentry

From tests/surface/reject/R-cap-self-backing.weir.

```weir
// A `with` cannot pass its own capability to its handler constructor (R-NoReentry).
handler ArenaOver for Alloc in up with up: Alloc { fallible fn alloc(l: Layout) { up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
fn main() -> Int { with a = ArenaOver[a] { 1 } }
```

```text
error[R-NoReentry]: `ArenaOver` is given `a`, the capability it is creating, which it cannot be
                    given
 --> example.weir:3:20
  |
3 | fn main() -> Int { with a = ArenaOver[a] { 1 } }
  |                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

## R-OnAbort

From tests/surface/reject/R-retire-block-edge.weir.

```weir
// An abort to an outer handler escapes the `with` of a handler whose state holds a box, and with it the `on_abort` block
effect Db { fn log(m: Str); }
handler DbLog for Db { fn log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin() -> Tx with Db { log("begin"); Tx {} }
fn commit(tx: Tx) with Db { log("commit"); discard tx }
fn rollback(tx: Tx) with Db { log("rollback"); discard tx }
struct N: forget { x: Int }
effect K { fn k(); }
handler Keep(b: Box<N>) for K with f: Free { fn k() {} finally { let b = self.b; destroy b } }
fn main() with Throw, Alloc {
    with DbLog {
        let tx = begin();
        throw("boom") on_abort {
            rollback(tx);
            with k = Keep(new N { x: 1 }) { throw("x") }
        };
        commit(tx)
    }
}
```

```text
error[R-OnAbort]: `Throw.throw` is an A edge (`throw: raise`)
  --> example.weir:17:45
   |
17 |             with k = Keep(new N { x: 1 }) { throw("x") }
   |                                             ^^^^^^^^^^
   = cleanup cannot unwind (handle the abort inside the block, or use a terminal capability)
note: in this `on_abort` block
  --> example.weir:15:32
   |
15 |         throw("boom") on_abort {
   |                                ^
...
18 |         };
   |         ^
```

## R-OverflowFact

From tests/surface/reject/R-const-fact-overflow.weir.

```weir
// A-const-fact-term with `LIMIT = 210`: `49 + 210` leaves `u8`, and the fact fragment cannot prove the addition
const LIMIT: u8 = 210;
fn bump(x: u8) -> u8 { if x < 50 { x + LIMIT } else { x } }
fn main() -> u8 { bump(49) }
```

```text
error[R-OverflowFact]: `+` may overflow
 --> example.weir:3:36
  |
3 | fn bump(x: u8) -> u8 { if x < 50 { x + LIMIT } else { x } }
  |                                    ^^^^^^^^^
  = no fact keeps `x` below the top of the range of `u8`; the facts here about `x`: x <= 49, which
    keep `x + 1` in range, not `x + 210`; put `Panic` in the row to trap instead, use a wrapping or
    `checked_` form, or establish it with a dominating `if`
help: add `Panic` to the row of `bump`
  |
3 | fn bump(x: u8) -> u8 with Panic { if x < 50 { x + LIMIT } else { x } }
  |                      +++++++++++
```

## R-Override

From tests/surface/reject/R-provided-override-result.weir.

```weir
trait Gauge {
    fn level(&self) -> Int;
    fn doubled(&self) -> Int {
        self.level() *% 2
    }
}

struct Tank {}

impl Gauge for Tank {
    fn level(&self) -> Int {
        1
    }
    fn doubled(&self) -> Bool {
        true
    }
}

fn main() -> Int {
    Tank {}.level()
}
```

```text
error[R-Override]: `Tank::doubled` runs for `Gauge::doubled`, whose result here is `Int`, not `Bool`
  --> example.weir:14:26
   |
14 |     fn doubled(&self) -> Bool {
   |                          ^^^^
```

## R-Owner

From tests/surface/reject/R-alloc-other-region-active.weir.

```weir
// `s.alloc` taken inside `with t { … }` for a different region `t`: activation is per region.
struct P: forget { x: Int }
fn main() with Alloc { let s = arena(); let t = arena(); let b = with t { new[s.alloc] P { x: 1 } }; destroy b }
```

```text
error[R-Owner]: `s.alloc` is ambient only inside `with s { … }`
 --> example.weir:3:79
  |
3 | ... = with t { new[s.alloc] P { x: 1 } }; destroy b }
  |                    ^^^^^^^
```

## R-PanicSite

From tests/surface/reject/R-unwrap-no-panic.weir.

```weir
// `unwrap` on `Option<T>` may panic on `None`, so calling it without a `Panic` capability is R-PanicSite.
pub fn take(o: Option<u32>) -> u32 {
    unwrap[](o)
}
fn main() -> u32 {
    take(None)
}
```

```text
error[R-PanicSite]: `unwrap` may panic, so it needs a `Panic` capability
 --> example.weir:3:5
  |
3 |     unwrap[](o)
  |     ^^^^^^^^^^^
  = add `Panic` to the row; or use `+%`/`-%`/`*%`, `saturating_*`, `checked_*`, `match` on `Option`,
    or `gen_live(p, g)` for a panic-free form
```

## R-Par

From tests/surface/reject/R-par-handler-not-cross.weir.

```weir
effect Work {
    fn run() -> Int;
}

handler Sum: shared for Work with Panic, th: Threads, Lock {
    fn run() {
        let total = mutex(0);
        par[th] i in 0..2 {
            total.with_lock(|t| { *t += i + 1 });
        }
        total.with_lock(|t| *t)
    }
}

fn main() -> Int with Panic, Threads, Lock {
    with Sum { run() }
}
```

```text
error[R-Par]: `par` is written only in a `cross` handler, and `Sum` is not
  --> example.weir:8:9
   |
 8 |         par[th] i in 0..2 {
   |         ^^^^^^^^^^^^^^^^^^^
 9 |             total.with_lock(|t| { *t += i + 1 });
10 |         }
   |         ^
   = its branches run its clauses on several threads (add `cross`)
```

## R-Path

From tests/surface/reject/R-fs-path-without-dir.weir.

```weir
// `op_openat(&f, 1)` names a file by a path alone, with no directory to resolve it beneath.
use std::device::{op_openat, sys_run, op_close};

fn main() -> Int with Sys, Panic {
    let f = [0u8; 1];
    f.put_str(0, "f");
    match sys_run(op_openat(&f, 1)) {
        Ok(fd) => {
            sys_run(op_close(fd));
            0
        },
        Err(e) => e,
    }
}
```

```text
error[R-Path]: `op_openat` takes 4 operands, 2 given
 --> example.weir:7:19
  |
7 |     match sys_run(op_openat(&f, 1)) {
  |                   ^^^^^^^^^^^^^^^^
  = the directory `&Fd` its path resolves beneath, then the path; no op names a file by a path alone
```

## R-Reflect

From tests/surface/reject/R-reflect-every-field.weir.

```weir
use std::cmp::{DeriveEq, Eq};

struct A(pub u32): copy;

struct B(pub u32): copy;

struct P {
    a: A,
    n: Int,
    b: B,
    c: A,
    d: Option<B>,
}

impl Eq for P = DeriveEq;

fn main() {}
```

```text
error[R-Reflect]: `P` does not satisfy `T: reflect(Eq)` of handler `DeriveEq`
  --> example.weir:15:17
   |
15 | impl Eq for P = DeriveEq;
   |                 ^^^^^^^^
   = field `a: A` of `P` has no canonical `Eq`; field `b: B` of `P` has no canonical `Eq`; field
     `d: Option<B>` of `P` has no canonical `Eq`: `canon Eq<Option<T>>` matches it at `T = B`, and
     no canonical handler of `Eq<B>` serves `T: canon(Eq)` of `canon Eq<Option<T>>`
```

## R-RegionRef

From tests/surface/reject/R-arena-queue.weir.

```weir
// a queue owns continuations (needs_drop), so an arena cannot hold it
use std::sched::{queue};

fn main() with Alloc { let a = arena(); let _r = alloc_ref(a, queue()); }
```

```text
error[R-RegionRef]: arena `a` runs no destructors and frees no boxes, and `Queue<_, _>` must be
                    destroyed (use `tracked_arena`, or `leak_ref` for a `forget` type)
 --> example.weir:4:50
  |
4 | fn main() with Alloc { let a = arena(); let _r = alloc_ref(a, queue()); }
  |                                                  ^^^^^^^^^^^^^^^^^^^^^
```

## R-Residual

From tests/surface/reject/R-rt-diverge.weir.

```weir
// Unbounded recursion performs `diverge`, which `realtime` excludes.
fn spin() -> Int within realtime { spin() +% 1 }
fn main() -> Int { spin() }
```

```text
error[R-Residual]: the residual row of `spin` contains `diverge`, which `realtime` excludes
 --> example.weir:2:36
  |
2 | fn spin() -> Int within realtime { spin() +% 1 }
  |                                    ^^^^^^
note: `spin` runs within `realtime` here
 --> example.weir:2:25
  |
2 | fn spin() -> Int within realtime { spin() +% 1 }
  |                         ^^^^^^^^
```

## R-ShapeStable

From tests/surface/reject/R-exit-region-option-list-shape.weir.

```weir
// Borrowing into `n.next`'s `Some(next_ref)` payload through `n: Ref<Node> in r` (a non-unique path) is rejected by R-ShapeStable
struct Node: forget { val: Int, next: Option<Ref<Node>> }

fn step_bad<r>(n: Ref<Node> in r) -> Int {
    match &n.next {
        Some(next_ref) => {
            n.next = None;
            (*next_ref).val
        },
        None => 0,
    }
}

fn main() -> Int with Alloc {
    let r = arena();
    let n2 = alloc_ref(r, Node { val: 20, next: None });
    let n1 = alloc_ref(r, Node { val: 10, next: Some(n2) });
    step_bad(n1)
}
```

```text
error[R-ShapeStable]: cannot borrow into an enum payload through a non-unique path (a `Ref<T>`, or
                      `shared` handler state)
 --> example.weir:6:9
  |
6 |         Some(next_ref) => {
  |         ^^^^^^^^^^^^^^
  = another alias could change the variant
```

## R-SharedState

From tests/surface/reject/R-shared-state-cell-borrow.weir.

```weir
// R-SharedState clause 8 (decisions 8061, 8065): every clause of a `shared` handler may write a `mut` field in place, so none borrows it, even for a borrow that never leaves the clause; `get` reads it by copy (`self.n`) instead. As `Cell<T>` in Rust is read and replaced by value, never borrowed. A type rule: nothing writes `n` while `p` is held here, and no monitor fires.
effect Counter { fn get() -> Int; fn bump(); }
handler C(mut n: Int): shared for Counter {
    fn get() { let p = &self.n; *p }
    fn bump() { self.n = self.n +% 1; }
}
fn main() -> Int {
    with c = C(1) {
        c.bump();
        c.get()
    }
}
```

```text
error[R-SharedState]: this borrows `self.n`, a `mut` field of a `shared` receiver's state, which
                      every clause of the instance may write in place
 --> example.weir:4:24
  |
4 |     fn get() { let p = &self.n; *p }
  |                        ^^^^^^^
  = read it by copy and write it by assignment or `replace`, or declare it without `mut` or the
    receiver exclusive
```

## R-Spawn

From tests/surface/reject/R-share-excl.weir.

```weir
// An `excl` token is affine; a task may run on another thread
use std::task::{Pool};
effect Log { fn log(m: Str); }
handler CountingLog(mut n: Int) for Log with Panic { fn log(m: Str) { self.n += 1; event(m) } }
fn main() with Panic, Alloc, Reactor, Sys, Threads {
    with ctr = CountingLog(0) {
        with Pool(slots(), 2, atomic(false)) { spawn(|| ctr.log("hi")) }
    }
}
```

```text
error[R-Spawn]: the child may start on another thread, and it captures `ctr`, a non-portable `Log`
                token (its handler has fields and an exclusive receiver, and its clauses write its
                state plainly; R-ShareCap, R-SharedState)
 --> example.weir:7:48
  |
7 |         with Pool(slots(), 2, atomic(false)) { spawn(|| ctr.log("hi")) }
  |                                                ^^^^^^^^^^^^^^^^^^^^^^^
```

## R-Store

From tests/surface/reject/R-store-out-param-lend.weir.

```weir
// A capability's holder positions include what its ops hand out through `&mut` parameters, which its state, outer storage of `g`, stands for (R-Store clauses 6, 14, 15). Borrow-liveness monitor.
effect E { fn fill(o: &mut Option<&mut &Int>); fn rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: Box<&mut &Int>) for E with Free { fn fill(o: &mut Option<&mut &Int>) { *o = Some(reb(*self.k)); } fn rd() { ***self.k } finally { let b = self.k; destroy b } }
fn g() -> Int with E { { let x = 5; let o: Option<&mut &Int> = None; fill(&mut o); if let Some(q) = o { *q = &x; }; 0 }; let _y = 9; rd() }
fn main() -> Int with Alloc, Free { let z = 1; let r = &z; with H(Box::new(&mut r)) { g() } }
```

```text
error[R-Store]: this may store a borrow of `x` into what an op of a capability this code was handed
                lends, which outlives it
 --> example.weir:5:105
  |
5 | ...t Some(q) = o { *q = &x; }; 0 }; let _y = 9; rd() }
  |                    ^^^^^^^
```

## R-TypeBound

From tests/surface/reject/R-option-unwrap-or-owning-default.weir.

```weir
use std::string::{String};

fn main() -> usize with Alloc {
    let o: Option<String> = None;
    let d = String::new();
    let s = o.unwrap_or(d);
    s.byte_len()
}
```

```text
error[R-TypeBound]: destroying `String in heap` runs the drop glue of `std::buf::Buf`, which needs
                    `Free in heap`, which `T`'s `drops` bound on `Option::unwrap_or` does not supply
 --> example.weir:6:13
  |
6 |     let s = o.unwrap_or(d);
  |             ^^^^^^^^^^^^^^
```

## R-UnsafeScope

From tests/surface/reject/R-unsafe-surface-raw-outside.weir.

```weir
use std::raw::{alloc_raw, ptr_read};

fn main() -> u64 with Alloc {
    let p = alloc_raw::<u64>(1usize);
    ptr_read(p)
}
```

```text
error[R-UnsafeScope]: `ptr_read` may break memory safety: write it inside `unsafe { … }`
 --> example.weir:5:5
  |
5 |     ptr_read(p)
  |     ^^^^^^^^^^^
```

## R-UnusedCap

From tests/surface/reject/R-unused-cap-main.weir.

```weir
// `main`'s root grant is judged too: it never panics, so its `Panic` is authority it does not need.
fn main() -> Int with Panic {
    4
}
```

```text
error[R-UnusedCap]: `main` declares `Panic` and never uses it
 --> example.weir:2:23
  |
2 | fn main() -> Int with Panic {
  |                       ^^^^^
  = nothing in its code performs on it, supplies it or captures it, and its signature does not need
    it
help: delete the unused `Panic`
  |
2 | fn main() -> Int {
```

## S-Builtin

From tests/surface/reject/S-builtin-outside-std.weir.

```weir
#[builtin]
pub fn slot_next(s: Int) -> Bool;

#[builtin]
pub type Rc<T>;

fn main() -> Int {
    0
}
```

```text
error[S-Builtin]: `#[builtin]` declares what the compiler implements, which only std's modules do
 --> example.weir:1:1
  |
1 | #[builtin]
  | ^^^^^^^^^^

error[S-Builtin]: `#[builtin]` declares what the compiler implements, which only std's modules do
 --> example.weir:4:1
  |
4 | #[builtin]
  | ^^^^^^^^^^
```

## S-Cap

From tests/surface/reject/R-box-value-no-alloc.weir.

```weir
fn f() -> Int { let b = Box::new(1); *b }
fn main() -> Int with Alloc { f() }
```

```text
error[S-Cap]: no `Alloc` capability in scope
 --> example.weir:1:25
  |
1 | fn f() -> Int { let b = Box::new(1); *b }
  |                         ^^^^^^^^^^^
help: add `Alloc` to the row of `f`
  |
1 | fn f() -> Int with Alloc { let b = Box::new(1); *b }
  |               +++++++++++
```

## S-Coherence

From tests/surface/reject/R-surface-oncecell-impl-outside-home.weir.

```weir
use std::cell::{OnceCell};
impl<T> OnceCell<T> {
    fn peek(&self) -> Bool { match self.get() { Some(_) => true, None => false } }
}
fn main() -> Int { 0 }
```

```text
error[S-Coherence]: inherent `impl` must be written in the module of its type
 --> example.weir:2:1
  |
2 | impl<T> OnceCell<T> {
  | ^^^^^^^^^^^^^^^^^^^^^
3 |     fn peek(&self) -> Bool { match self.get() { Some(_) => true, None => false } }
4 | }
  | ^
```

## S-EffectGeneric

From tests/surface/reject/R-foreign-generic-handler.weir.

```weir
effect Desc {
    fn close(fd: i32) -> i32;
}

handler Trace<E: effect>: link for E with E {
    fn _<A, R>(op: Op, args: A) -> R {
        forward(args)
    }
}

fn main() -> Int {
    0
}
```

```text
error[S-EffectGeneric]: effect-generic handler `Trace` is no `link` handler
 --> example.weir:5:27
  |
5 | handler Trace<E: effect>: link for E with E {
  |                           ^^^^
  = the root supplies a foreign effect one handler of that effect
```

## S-Forward

From tests/surface/reject/S-forward-refused-op.weir.

```weir
effect Shop {
    fn plain() -> Int;
    fn name() -> &{self} Str;
    fn each(f: fn(Int) -> Int) -> Int;
    fn work(f: held fn());
    raise fn stop(why: &[u8]) -> !;
}

handler Front: shared for Shop with Shop {
    fn plain() { 1 }
    ..Shop
}

fn main() {}
```

```text
error[S-Forward]: `..Shop` cannot forward `name`
  --> example.weir:11:5
   |
11 |     ..Shop
   |     ^^^^^^
   = its result borrows the state of the handler that answers it, and a clause lends only its own
     handler's (core.md R-HandOut): write its clause, `fn name() { … }`

error[S-Forward]: `..Shop` cannot forward `each`
  --> example.weir:11:5
   |
11 |     ..Shop
   |     ^^^^^^
   = its parameter `f` is a callback, which a clause may call and not hand on (core.md R-NoReentry):
     write its clause, `fn each(f) { … }`

error[S-Forward]: `..Shop` cannot forward `work`
  --> example.weir:11:5
   |
11 |     ..Shop
   |     ^^^^^^
   = its parameter `f` is a `held` task, which a clause starts in a `Group` of its handler's own
     (core.md R-Held): write its clause, `fn work(f) { … }`

error[S-Forward]: `..Shop` cannot forward `stop`
  --> example.weir:11:5
   |
11 |     ..Shop
   |     ^^^^^^
   = its parameter `why` borrows from the caller, which a `raise` unwinds before the clause runs
     (core.md R-Escape): write its clause, `fn stop(why) { … }`
```

## S-Inline

From tests/surface/reject/S-inline-const.weir.

```weir
#[inline(never)]
const N: Int = 3;

fn main() -> Int {
    N
}
```

```text
error[S-Inline]: `#[inline(never)]` on a `const`, which is no call
 --> example.weir:1:1
  |
1 | #[inline(never)]
  | ^^^^^^^^^^^^^^^^
  = an inline hint goes before a function, a method or a handler clause, each compiled as a call of
    its own
```

## S-Match

From tests/surface/reject/S-match-fact-guard-bound-twice.weir.

```weir
// A guard's pattern binds a name once, as a `let`'s does
fn f(k: usize) -> Option<(usize, usize)> ensures Some((i, i)) => i < 3 { if k < 2 { Some((1, 2)) } else { None } }
fn main() -> usize { 0 }
```

```text
error[S-Match]: `i` is bound twice in one pattern
 --> example.weir:2:59
  |
2 | ...nsures Some((i, i)) => i < 3 { if k < 2 { Some((1, 2)) } else { None } }
  |                    ^
```

## S-Module

From tests/surface/reject/R-module-missing.weir.

```weir
use nosuch;
fn main() -> Int { 42 }
```

```text
error[S-Module]: cannot load module `nosuch` (nosuch.weir)
 --> example.weir:1:1
  |
1 | use nosuch;
  | ^^^^^^^^^^^
```

## S-Name

From tests/surface/reject/S-name-index-unknown-once.weir.

```weir
fn main() -> Int { nope[0] }
```

```text
error[S-Name]: `nope` is not in scope
 --> example.weir:1:20
  |
1 | fn main() -> Int { nope[0] }
  |                    ^^^^
```

## S-Parse

From tests/surface/reject/S-parse-interpolated-brace.weir.

```weir
fn main() -> usize { f"{\"a\":1}".len() }
```

```text
error[S-Parse]: unexpected character '\\' in a hole of an interpolated literal, which a `{` opens
 --> example.weir:1:25
  |
1 | fn main() -> usize { f"{\"a\":1}".len() }
  |                         ^
  = the character `{` is written `{{`, and `}` is `}}`

error[S-Parse]: unterminated interpolated literal
 --> example.weir:1:22
  |
1 | fn main() -> usize { f"{\"a\":1}".len() }
  |                      ^^^^^^^^^^^^^^^^^^^^
  = it ends on its line with `"`, each `{` of its holes closed by a `}`

error[S-Parse]: expected `}`, found end of input
 --> example.weir:2:1
  |
2 |
  | ^
```

## S-Type

From tests/surface/reject/S-type-fact-const-expr-float.weir.

```weir
// An operand of a fact term's constant part is a `const` of its own type, an integer's: `1.5 * 2.0` is an `f64`
fn f(n: usize) -> usize requires n < 1.5 * 2.0 { n }
fn main() -> usize { f(1) }
```

```text
error[S-Type]: `1.5 * 2.0` is a `f64`: a fact term's constant part is an integer
 --> example.weir:2:38
  |
2 | fn f(n: usize) -> usize requires n < 1.5 * 2.0 { n }
  |                                      ^^^^^^^^^
```

## S-Unsafe

From tests/surface/reject/R-unsafe-surface-scope-end-drop.weir.

```weir
struct S: destruct { v: Int } drop { event("drop") }

fn main() -> Int {
    unsafe {
        let s = S { v: 1 };
        s.v
    }
}
```

```text
error[S-Unsafe]: inside `unsafe { … }` nothing is destroyed implicitly, and `s` would be destroyed
                 here
 --> example.weir:7:5
  |
7 |     }
  |     ^
  = write `destroy s` where it should end, or move it, so the destructions `unsafe` code runs are
    written in it
```

## S-Unwind

From tests/surface/reject/R-unwind-closure-move-before-abort.weir.

```weir
struct S { v: Int } drop { event("drop") }
fn consume(s: S) -> Int { s.v }
fn take_fn(f: fn() -> Int, x: Int) -> Int { f() +% x }
fn fail() -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let a = S { v: 1 };
    take_fn(|| -> Int { consume(a) }, fail())
}
```

```text
error[S-Unwind]: bind the call that may abort before moving `a`
 --> example.weir:7:13
  |
7 |     take_fn(|| -> Int { consume(a) }, fail())
  |             ^^^^^^^^^^^^^^^^^^^^^^^^
```

## W-Abort

From tests/surface/reject/R-abort-tail-clause.weir.

```weir
// A `tail` clause cannot `abort`: only a `fallible` clause has an abort exit
effect Get { fn get() -> Int; }
handler H for Get { fn get() { abort(1) } }
fn main() -> Int { with g = H { g.get() } }
```

```text
error[W-Abort]: `abort` is used only in `fallible` clauses
 --> example.weir:3:32
  |
3 | handler H for Get { fn get() { abort(1) } }
  |                                ^^^^^^^^
```

## W-Align

From tests/surface/reject/R-align-surface-not-pow2.weir.

```weir
enum Tag: copy align(48) {
    X(u8),
    Y,
}
fn main() -> Int {
    match Tag::Y {
        Tag::X(n) => Int::from(n),
        Tag::Y => 0,
    }
}
```

```text
error[W-Align]: `align(48)`: an alignment is a power of two from 1 to 4096
 --> example.weir:1:16
  |
1 | enum Tag: copy align(48) {
  |                ^^^^^^^^^
```

## W-Arity

From tests/surface/reject/R-row-copy-method-call-arity.weir.

```weir
use std::iter::Iterator;

struct Square {
    side: Int,
}

impl Square {
    fn area(&self) -> Int {
        self.side *% self.side
    }
}

fn total<I: Iterator<Item = Int>>(it: &mut I, s: &Square) -> Int with I::E {
    let t = 0;
    while let Some(x) = it.next() {
        t = t +% x;
    }
    t +% s.area(2)
}

fn main() -> Int {
    let s = Square { side: 2 };
    let it = (0..3).iter();
    total(&mut it, &s)
}
```

```text
error[W-Arity]: method `Square::area` takes 0 arguments, 1 given
  --> example.weir:18:10
   |
18 |     t +% s.area(2)
   |          ^^^^^^^^^

error[W-Arity]: method `Square::area` takes 0 arguments, 1 given
  --> example.weir:24:5
   |
24 |     total(&mut it, &s)
   |     ^^^^^^^^^^^^^^^^^^
note: in `total` at `I::E` = {}
  --> example.weir:24:5
   |
24 |     total(&mut it, &s)
   |     ^^^^^^^^^^^^^^^^^^
```

## W-ClosureBorrow

From tests/surface/reject/R-closure-borrow-with-lock-once.weir.

```weir
fn main() -> Int with Lock {
    let m = mutex(0);
    let _r = m.with_lock(|n| n);
    1
}
```

```text
error[W-ClosureBorrow]: `with_lock` callback cannot return `&mut Int`, which can hold a borrow
 --> example.weir:3:26
  |
3 |     let _r = m.with_lock(|n| n);
  |                          ^^^^^
```

## W-Const

From tests/surface/reject/R-const-type-box.weir.

```weir
// A `Box` is not frozen: the value would hold storage in `ct`, which ends with the evaluation
struct P: forget { x: Int }
const B: Box<P> = new P { x: 1 };
fn main() -> Int { 1 }
```

```text
error[W-Const]: `B` has type `Box<P>`, which is not frozen
 --> example.weir:3:10
  |
3 | const B: Box<P> = new P { x: 1 };
  |          ^^^^^^
  = a `const` is `Unit`, `Bool`, `char`, an integer, a float, `Str`, a `&[u8]` view of static bytes,
    or an array, or a `forget` struct or enum without a home, whose elements and fields are frozen;
    build the value where it is used, in a function `fn b()` returning `Box<P>`, or in a local
```

## W-Exit

From tests/surface/reject/R-closure-exit-break.weir.

```weir
use std::fun::{};

fn apply<F: Fn(Int) -> Option<Int>>(f: F, x: Int) -> Option<Int> with F::E {
    f(x)
}

fn call_back(x: Int, f: fn(Int) -> Option<Int>) -> Option<Int> {
    f(x)
}

fn main() -> Int {
    let t = 0;
    for i in 0..3 {
        t = t +% apply(|x| {
            if x > 1 { break };
            Some(x)
        }, i).unwrap_or(0);
        t = t +% call_back(i, |x| {
            if x > 1 { continue };
            Some(x)
        }).unwrap_or(0);
    }
    t
}
```

```text
error[W-Exit]: `continue` is outside any `loop` in this body
  --> example.weir:19:24
   |
19 |             if x > 1 { continue };
   |                        ^^^^^^^^

error[W-Exit]: `break` is outside any `loop` in this body
  --> example.weir:15:24
   |
15 |             if x > 1 { break };
   |                        ^^^^^
```

## W-ExplicitDrop

From tests/surface/reject/R-project-temporary-box.weir.

```weir
// Projecting `v` out of a fresh box drops the box, so its storage is never reclaimed by `free` (W-ExplicitDrop).
struct P: forget { v: Int }
fn main() -> Int with Alloc {
    (new P { v: 1 }).v
}
```

```text
error[W-ExplicitDrop]: `(new P { v: 1 }).v` reads `v` out of a temporary `Box<P> in heap` it never
                       binds, which drops the rest without `destroy`
 --> example.weir:4:5
  |
4 |     (new P { v: 1 }).v
  |     ^^^^^^^^^^^^^^^^^^
  = bind the value first (`let v = …;`), use `v` (`for x in &v`, `v.len()`), then destroy it
```

## W-FieldLoop

From tests/surface/reject/R-variant-lit-reflect-param.weir.

```weir
enum Colour: copy { R, G }

fn first<T: reflect>() -> Option<T> {
    comptime for v in variants::<T>() { return Some([v] {}) };
    None
}

fn main() -> Int { match first::<Colour>() { Some(_) => 1, None => 0 } }
```

```text
error[W-FieldLoop]: `[v] {}` builds a variant with no payload field, but `T` is a type parameter,
                    and no bound promises its variants have no payload field
 --> example.weir:4:53
  |
4 |     comptime for v in variants::<T>() { return Some([v] {}) };
  |                                                     ^^^^^^
  = build it with `[v] { [f]: e }`
```

## W-FnValue

From tests/surface/reject/R-fnvalue-block-tail.weir.

```weir
// `let d = { c; g }` ends in callback `g`; the summary of closure `c`, an earlier statement, must not stand for it.
struct L: linear { x: Int }
fn run(g: fn()) {
    let c = || {};
    let d = { c; g };
    let l = L { x: 1 };
    d();
    discard l;
}
fn main() with t: Throw {
    run(|| { t.throw("boom") })
}
```

```text
error[W-FnValue]: `d` binds a fn value with no known summary
 --> example.weir:5:5
  |
5 |     let d = { c; g };
  |     ^^^^^^^^^^^^^^^^^
  = bind a closure literal, or give `d` a boxed closure's type, `Box<dyn Fn(…) -> …>`

error[W-FnValue]: `d` is a fn value with no known summary
 --> example.weir:7:5
  |
7 |     d();
  |     ^^^
  = only closures bound by `let`, callback parameters and boxed closures (`Box<dyn Fn(…) -> …>`) can
    be called
```

## W-GuardMoved

From tests/surface/reject/R-guard-nested-double.weir.

```weir
// One abort crosses both guards: the inner one destroys `g`, then the outer one destroys it again.
struct G: destruct { n: Int } drop { event("drop") }
fn main() -> Int with t: Throw {
    let g = G { n: 1 };
    let v = { t.throw("x") on_abort { destroy g; }; 1 } on_abort { destroy g; };
    v
}
```

```text
error[W-GuardMoved]: `t.throw` may abort through a guard that names `g`, which is moved or consumed
                     by then (by this code or by an inner guard on the same abort)
 --> example.weir:5:15
  |
5 |     let v = { t.throw("x") on_abort { destroy g; }; 1 } on_abort { destroy g; };
  |               ^^^^^^^^^^^^
```

## W-Hole

From tests/surface/reject/R-hole-expected-cap.weir.

```weir
// `?todo` elaborates to `?todo: Int`, the type of its `let`; the notes name `alloc` and `t`.
fn f(x: Int) -> Int with Panic, t: Throw {
    let n: Int = ?todo;
    if x < n { t.throw("small") } else { x + n }
}

fn main() -> Int with Panic, t: Throw { f(1) }
```

```text
error[W-Hole]: `?todo` is an unfilled hole
 --> example.weir:3:18
  |
3 |     let n: Int = ?todo;
  |                  ^^^^^
note: expected type: Int
 --> example.weir:3:18
  |
3 |     let n: Int = ?todo;
  |                  ^^^^^
note: capability in scope: Panic: Panic
 --> example.weir:3:18
  |
3 |     let n: Int = ?todo;
  |                  ^^^^^
note: capability in scope: t: Throw<Str>
 --> example.weir:3:18
  |
3 |     let n: Int = ?todo;
  |                  ^^^^^
```

## W-Link

From tests/surface/reject/R-foreign-extern-outside.weir.

```weir
effect Desc {
    fn close(fd: i32) -> i32;
}

extern "C" fn c_close(fd: i32) -> i32 with {block} link "close";

handler DescLib: link for Desc {
    fn close(fd: i32) {
        c_close(fd)
    }
}

handler DescSim: model for Desc {
    fn close(fd: i32) {
        c_close(fd)
    }
}

fn raw_close(fd: i32) -> i32 {
    c_close(fd)
}

fn main() -> Int with Desc {
    Int::from(raw_close(3i32)) +% Int::from(close(4i32))
}
```

```text
error[W-Link]: `c_close` has authority, so it is called only in a `link` handler
  --> example.weir:20:5
   |
20 |     c_close(fd)
   |     ^^^^^^^^^^^
   = code reaches it through its foreign effect's ops, which the root supplies

error[W-Link]: `c_close` has authority, so it is called only in a `link` handler
  --> example.weir:15:9
   |
15 |         c_close(fd)
   |         ^^^^^^^^^^^
   = code reaches it through its foreign effect's ops, which the root supplies
```

## W-Move

From tests/surface/reject/R-dyn-box-moved-into-box.weir.

```weir
fn main() -> Int with Alloc {
    let f: Box<dyn Fn(Int) -> Int> = |x| x +% 1;
    let g: Box<dyn Fn(Int) -> Int> = |x| f(x) *% 2;
    f(1) +% g(1)
}
```

```text
error[W-Move]: use of moved value `f`
 --> example.weir:4:5
  |
4 |     f(1) +% g(1)
  |     ^^^^
```

## W-Name

From tests/surface/reject/R-variant-dup-field.weir.

```weir
enum E: forget { V { x: Int, x: Bool } }
fn main() -> Int { 0 }
```

```text
error[W-Name]: variant `V` declares field `x` twice
 --> example.weir:1:30
  |
1 | enum E: forget { V { x: Int, x: Bool } }
  |                              ^^^^^^^
```

## W-Root

From tests/surface/reject/R-main-value-param.weir.

```weir
// `main` takes only capability parameters: the root supplies no values.
fn main(x: Int) -> Int { x }
```

```text
error[W-Root]: `main` takes only capability parameters
 --> example.weir:2:9
  |
2 | fn main(x: Int) -> Int { x }
  |         ^^^^^^
```

## W-Type

From tests/surface/reject/R-bytes-repeat-over-max.weir.

```weir
fn main() -> usize { let b = [0u8; 2000000]; b.len() }
```

```text
error[W-Type]: `array_repeat` takes a literal or `usize` `const` length from 0 to 1048576
 --> example.weir:1:36
  |
1 | fn main() -> usize { let b = [0u8; 2000000]; b.len() }
  |                                    ^^^^^^^
```
