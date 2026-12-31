# Rule examples

One program per rule that `weir check` rejects with that rule alone, and what it prints for the program saved as `example.weir`: what `weir explain <rule>` shows after the rule's statement (`src/rules.rs` embeds this file). Generated from the smallest case of each rule in tests/surface/reject (`tests/spec.rs`); `WEIR_BLESS=1 cargo test --test spec` rewrites it. A rule with no section has no surface case that reports it alone.

## R-AllocNoSuspend

From tests/surface/reject/R-alloc-suspend.weir.

```weir
// Allocator handler cannot suspend.
handler AsyncPool for Alloc in up with io: Io, up: Alloc {
    fallible fn alloc(l: Layout) {
        io.readable();
        up.alloc(l)
    }
    fn free(p: Mem) {
        up.free(p)
    }
    fn resize(p: &mut Mem, l: Layout) {
        up.resize(p, l)
    }
}

fn main() with Alloc {
    with io = LocalExecutor { with p = AsyncPool { () } }
}
```

```text
error[R-AllocNoSuspend]: `Alloc` clause `alloc` may suspend
 --> example.weir:4:9
  |
4 |         io.readable();
  |         ^^^^^^^^^^^^^
  = every allocation site would become a suspension point
```

## R-Bound

From tests/surface/reject/R-bound-callback-row-any.weir.

```weir
use std::string::{print};

fn value(show: fn() with Stdout) with Stdout {
    show()
}

fn main() with Stdout {
    value(|| print("a"))
}
```

```text
error[R-Bound]: the `Stdout` capability supplied for `Stdout` does not satisfy `print`'s bound
 --> example.weir:8:14
  |
8 |     value(|| print("a"))
  |              ^^^^^^^^^^
  = `Stdout: any`, as declared: write `Stdout any` in the row that gives it
```

## R-BoundSupply

From tests/surface/reject/R-bound-root-main-index-panic.weir.

```weir
// An index's implicit `Panic` is `main`'s capability, which the root supplies with its row `{heap, block, io, halt}`.
fn main() -> Int within realtime with Panic {
    let v = [1, 2, 3];
    let i = 5;
    v[i]
}
```

```text
error[R-BoundSupply]: the root supplies `main`'s `Panic` capability `Panic` with clause row {heap,
                      block, io, halt}
 --> example.weir:2:39
  |
2 | fn main() -> Int within realtime with Panic {
  |                                       ^^^^^
  = {heap, block, io} is not within `realtime`
note: `main` runs within `realtime` here
 --> example.weir:2:25
  |
2 | fn main() -> Int within realtime with Panic {
  |                         ^^^^^^^^
```

## R-Canon

From tests/surface/reject/R-interp-borrowed-sink.weir.

```weir
use std::string::{println};

fn main() with Stdout {
    let n = 1;
    println(&f"{n} items");
}
```

```text
error[R-Canon]: no canonical handler of `std::string::Display<&std::string::Formatted<Int, Str>>`
                serves `T: canon(std::string::Display)` of `println`
 --> example.weir:5:5
  |
5 |     println(&f"{n} items");
  |     ^^^^^^^^^^^^^^^^^^^^^^
```

## R-Canonical

From tests/surface/reject/R-canonical-nonlinear.weir.

```weir
// `#[on_abort = ...]` requires a linear struct
#[on_abort = close]
struct File: destruct {} drop {
    event("close")
}

fn close(f: File) {
    destroy f
}

fn main() {}
```

```text
error[R-Canonical]: `#[on_abort = close]` requires a linear type
 --> example.weir:2:1
  |
2 | #[on_abort = close]
  | ^^^^^^^^^^^^^^^^^^^
...
5 | }
  | ^
  = `File` already has a destruction policy
```

## R-Comptime

From tests/surface/reject/R-const-fuel.weir.

```weir
// `loop {}` never ends: the evaluation exhausts the compile-time fuel
const N: Int = loop {};

fn main() -> Int {
    N
}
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

From tests/surface/reject/R-conform-forward-gap.weir.

```weir
effect Up {
    fn a() -> Int;
}

effect More : Up {
    fn b() -> Int;
}

handler H: shared for More with Up {
    ..Up
}

fn main() {}
```

```text
error[R-Conform]: `H` has no clause for `b`
  --> example.weir:9:1
   |
 9 | handler H: shared for More with Up {
   | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
10 |     ..Up
11 | }
   | ^
```

## R-ContCapture

From tests/surface/reject/R-finally-borrowed-queue-resume.weir.

```weir
// `go(&mut q)` pops a continuation through the borrow and resumes it
use std::sched::{drop_empty, pop, push, queue};

effect Park {
    once fn park();
}

fn go(q: &mut Queue<Unit, once>) {
    let k = pop(q);
    resume k(())
}

handler Sched(mut q: Queue<Unit, once>) for Park {
    once fn park() cont k {
        push(self.q, k)
    }
    finally {
        let q = self.q;
        go(&mut q);
        drop_empty(q)
    }
}

fn main() {
    with s = Sched(queue()) {
        s.park();
        s.park()
    }
}
```

```text
error[R-ContCapture]: continuation `k` is not this code's
  --> example.weir:10:5
   |
10 |     resume k(())
   |     ^^^^^^^^^^^^
   = only a clause or `finally` owns its handler's continuations, and not what crossed an op, call
     or `with` boundary or is reached through a borrow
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

From tests/surface/reject/R-home-unplaced-free.weir.

```weir
// `H`'s home is the ambient region `_`; destroying it frees `h.b` there, and `free⟨_⟩` is not in `drop_it`'s Δ (an `Alloc` would supply it)
struct P: forget {
    x: Int,
}

struct H: forget {
    b: Box<P>,
}

fn main() -> Int with Alloc {
    drop_it(H { b: new P { x: 5 } })
}

fn drop_it(h: H) -> Int {
    let n = h.b.x;
    destroy h;
    n
}
```

```text
error[R-DropRow]: destroying `h: H` frees its storage, which needs a `Free` capability, and none is
                  in scope
  --> example.weir:16:5
   |
16 |     destroy h;
   |     ^^^^^^^^^
   = add `Free` to the row (an `Alloc` includes it)
```

## R-Dyn

From tests/surface/reject/R-dyn-captures-mut-borrow.weir.

```weir
fn main() -> Int with Alloc {
    let n = 0;
    let r = &mut n;
    let c: Box<dyn FnMut()> = || { *r = 1 };
    c();
    n
}
```

```text
error[R-Dyn]: the boxed closure captures `r: &mut Int`
 --> example.weir:4:31
  |
4 |     let c: Box<dyn FnMut()> = || { *r = 1 };
  |                               ^^^^^^^^^^^^^
  = a `dyn` closure's environment holds portable copies that reach no region handle and write
    through no borrow, and `dyn` boxes in its own region `heap`
```

## R-Edge

From tests/surface/reject/R-call-once-abort.weir.

```weir
// A call that passes a `once` capability takes an A edge, and linear `t` is unguarded (R-Call, R-Edge).
struct Tok: linear {}

fn finish(t: Tok) {
    discard t
}

fn wait() with Io {
    readable()
}

fn main() {
    with LocalExecutor {
        let t = Tok {};
        wait();
        finish(t)
    }
}
```

```text
error[R-Edge]: `wait` may abort, and linear value `t: Tok` is live and unguarded
  --> example.weir:15:9
   |
15 |         wait();
   |         ^^^^^^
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

From tests/surface/reject/R-envelope-let-bound.weir.

```weir
// The closure the typed `let` binds meets `fn(Int) -> Int within names except {Net}` and performs a `Net` op (decision 7158).
effect Net {
    fn get(k: Int) -> Int;
}

handler N for Net {
    fn get(k: Int) {
        k
    }
}

fn main() -> Int {
    with net = N {
        let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { net.get(t) };
        f(1)
    }
}
```

```text
error[R-Envelope]: the closure bound to `f` has envelope `names except {Net}`, but its residual row
                   contains `Net`, which `names except {Net}` excludes
  --> example.weir:14:77
   |
14 |         let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { net.get(t) };
   |                                                                             ^^^^^^^^^^
```

## R-Envelope-Decl

From tests/surface/reject/R-env-decl.weir.

```weir
// A `pub fn` whose callback parameter needs a narrower envelope than `{A, S}` must declare it (R-Envelope-Decl).
effect Db {
    fn log(m: Str);
}

handler DbLog for Db {
    fn log(m: Str) {
        event(m)
    }
}

// `Tx` designates no canonical abort consumer: one would guard `tx` implicitly (surface.md §9.6)
struct Tx: linear {}

fn begin() -> Tx with Db {
    Db.log("begin");
    Tx {}
}

fn commit(tx: Tx) with Db {
    Db.log("commit");
    discard tx
}

fn rollback(tx: Tx) with Db {
    Db.log("rollback");
    discard tx
}

fn parse(x: Int) -> Int with t: Throw {
    if x < 0 { t.throw("bad input") } else { x }
}

pub fn with_tx(f: fn(Int) -> Int) -> Int with Db any {
    let tx = begin();
    let r = f(1);
    commit(tx);
    r
}

fn main() -> Int with Panic {
    with DbLog { with_tx(|x| x + 1) }
}
```

```text
error[R-Envelope-Decl]: pub `with_tx` must declare the envelope of `f`
  --> example.weir:34:16
   |
34 | pub fn with_tx(f: fn(Int) -> Int) -> Int with Db any {
   |                ^^^^^^^^^^^^^^^^^
   = its inferred envelope {S} does not include {A, S}
```

## R-Escape

From tests/surface/reject/R-closure-result-param.weir.

```weir
// A closure's result cannot borrow its own by-value parameter.
fn main() -> Int {
    let f = |x: Int| -> &Int { &x };
    let b = f(1);
    *b
}
```

```text
error[R-Escape]: the result of the closure borrows parameter `x`, which ends with the call
 --> example.weir:3:32
  |
3 |     let f = |x: Int| -> &Int { &x };
  |                                ^^
```

## R-FFI-Unwind

From tests/surface/reject/R-abort-closure-extern-c.weir.

```weir
// A closure written in the clause carries its `abort`, which cannot cross a plain "C" frame.
effect E {
    fallible fn op() -> Int;
}

extern "C" fn call(f: fn() -> Int) -> Int {
    f()
}

handler F for E {
    fallible fn op() {
        let f = || -> Int { abort(5) };
        call(f)
    }
}

fn main() -> Int {
    with F { op() }
}
```

```text
error[R-FFI-Unwind]: callback `f` passed to extern "C" `call` may abort
  --> example.weir:13:9
   |
13 |         call(f)
   |         ^^^^^^^
   = an A edge cannot cross a plain "C" frame (declare "C-unwind")
```

## R-Forget

From tests/surface/reject/R-discard-forget-type.weir.

```weir
// `discard` is the linear counterpart of `forget`: a `forget` value is forgotten.
struct N: forget {
    x: Int,
}

fn main() -> Int {
    let n = N { x: 1 };
    discard n;
    0
}
```

```text
error[R-Forget]: `discard` consumes only a linear value
 --> example.weir:8:5
  |
8 |     discard n;
  |     ^^^^^^^^^
  = `N` is not linear: use `destroy`, or `forget` for a `forget` type
```

## R-FrameAlloc

From tests/surface/reject/R-answer-frame-alloc.weir.

```weir
use std::result::{catch};

effect File {
    once fn read(n: Int) -> Int;
    linear fn close(n: Int) -> Int;
}

struct Open {
    n: Int,
} drop with File {
    let _ = close(self.n);
}

handler Disk: shared for File with Throw<Int> {
    fn read(n) {
        if n > 1 { throw(n) };
        n
    }
    fn close(n) {
        n
    }
}

fn use_(n: Int) -> Int with File {
    let f = Open { n };
    read(f.n)
}

fn main() -> Int {
    let r = catch::<Int, Int>(|| {
        with Disk;
        use_(2)
    });
    r.unwrap_or(3)
}
```

```text
error[R-FrameAlloc]: this body's cleanup may suspend on `Disk` while a clause's `cancel` unwinds it,
                     nesting a second clause frame
  --> example.weir:31:9
   |
31 |         with Disk;
   |         ^^^^^^^^^^
32 |         use_(2)
33 |     });
   |     ^
   = `Disk` takes an `Alloc` capability for it
note: the code waiting on this operation is unwound here, while the clause's frame stays live
  --> example.weir:15:16
   |
15 |     fn read(n) {
   |                ^
...
18 |     }
   |     ^
help: add `Alloc` to the row of `Disk`
   |
14 | handler Disk: shared for File with Throw<Int>, Alloc {
   |                                              +++++++
```

## R-HandOut

From tests/surface/reject/R-scan-closure-answers-its-state.weir.

```weir
struct Sum {
    total: u64,
}

fn main() -> u64 {
    let a = [1u64, 2];
    let it = a.iter().scan(Sum { total: 0 }, |s, x| {
        s.total = s.total +% *x;
        Some(&s.total)
    });
    let p = it.next();
    let q = it.next();
    match (p, q) {
        (Some(p), Some(q)) => *p +% *q,
        _ => 0,
    }
}
```

```text
error[R-HandOut]: this `std::iter::Iterator` answers a `&u64`, which may borrow the `Sum` it lends
                  its `std::fun::Fn2` for one call only
  --> example.weir:11:13
   |
11 |     let p = it.next();
   |             ^^^^^^^^^
   = have that answer a value that borrows nothing of it (a copy: `x.id`, `*x`), or write a `for`
     loop

error[R-HandOut]: this `std::iter::Iterator` answers a `&u64`, which may borrow the `Sum` it lends
                  its `std::fun::Fn2` for one call only
  --> example.weir:12:13
   |
12 |     let q = it.next();
   |             ^^^^^^^^^
   = have that answer a value that borrows nothing of it (a copy: `x.id`, `*x`), or write a `for`
     loop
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
    with Loop(slots()) { spawn(|| event("a")) }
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

From tests/surface/reject/R-home-reserved-spelling.weir.

```weir
// An owner spelled `_` is a fresh region, not the caller's ambient one; `m`'s home stays `a`
struct L: forget {
    to: Ref<Int>,
}

fn f(l: &mut L) with Alloc {
    let _ = arena();
    l.to = alloc_ref(_, 5);
}

fn main() -> Int with Alloc {
    let a = arena();
    let m: L in a = L { to: alloc_ref(a, 1) };
    with a { f(&mut m) };
    *m.to
}
```

```text
error[R-Home]: field `to: Ref<Int> in _#1` is in region `_#1`, but the value's home is `_`
 --> example.weir:8:12
  |
8 |     l.to = alloc_ref(_, 5);
  |            ^^^^^^^^^^^^^^^
  = `_#1` is the region of an inner `_`, which shadows an outer `_`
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
struct C: destruct copy {
    x: Int,
}

fn main() {
    ()
}
```

```text
error[R-Kinds]: bitcopy `C` must be `forget` with no drop glue
 --> example.weir:2:1
  |
2 | struct C: destruct copy {
  | ^^^^^^^^^^^^^^^^^^^^^^^^^
3 |     x: Int,
4 | }
  | ^
```

## R-Linear

From tests/surface/reject/R-discard-unbounded-param.weir.

```weir
fn f<T>(x: T) {
    discard x
}


fn main() {
    f(1)
}
```

```text
error[R-Linear]: `discard` would abandon the continuations `x: T` may hold
 --> example.weir:2:5
  |
2 |     discard x
  |     ^^^^^^^^^
  = a `Cont` is consumed only by `resume`/`cancel`, a `Queue` only by `drop_empty`
```

## R-Loan

From tests/surface/reject/R-array-surface-borrow-then-write.weir.

```weir
fn main() -> Int with Panic {
    let a = [1, 2, 3];
    let r = &a[0];
    a[1] = 5;
    *r
}
```

```text
error[R-Loan]: `r` holds the shared loan `&a`, ended by `&mut a`
 --> example.weir:5:6
  |
5 |     *r
  |      ^
  = while a borrow is live, nothing else borrows its place `&mut` or writes it
note: the loan is taken here
 --> example.weir:3:14
  |
3 |     let r = &a[0];
  |              ^
note: and ended here
 --> example.weir:4:5
  |
4 |     a[1] = 5;
  |     ^
```

## R-Migrate

From tests/surface/reject/R-migrate-closure.weir.

```weir
// A closure's S edge through a `strict` executor keeps the policy at its call (R-Migrate)
fn main() -> Int with Alloc {
    with io = WorkStealing {
        let c = rc(1);
        let w = || { io.readable() };
        w();
        *c
    }
}
```

```text
error[R-Migrate]: `io.readable` may suspend under the `strict` migrating handler of `io`, and the
                  suspension state holds non-portable `c: Rc<Int> in heap`
 --> example.weir:5:22
  |
5 |         let w = || { io.readable() };
  |                      ^^^^^^^^^^^^^
```

## R-NoMove

From tests/surface/reject/R-fix-move.weir.

```weir
// A `fix` struct value cannot be moved after it is constructed.
struct Pinned: forget fix {
    n: Int,
}

fn main() -> Int {
    let p = Pinned { n: 1 };
    let q = p;
    q.n
}
```

```text
error[R-NoMove]: `p: Pinned` is `fix`; it cannot be moved after construction
 --> example.weir:8:13
  |
8 |     let q = p;
  |             ^
```

## R-NoReentry

From tests/surface/reject/R-no-reentry-lock-in-a-lock-by-a-generics-callback.weir.

```weir
fn run<F: Fn()>(m: &Mutex<Int>, f: F) with F::E, Lock {
    m.with_lock(|_v| f())
}

fn main() with Lock {
    let m = mutex(1);
    run(&m, || { m.with_lock(|v| { *v = 2 }) })
}
```

```text
error[R-NoReentry]: `run` holds the receiver of the capability supplied for its parameter 2, where
                    it may enter the one supplied for parameter 1
 --> example.weir:7:5
  |
7 |     run(&m, || { m.with_lock(|v| { *v = 2 }) })
  |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = one is the other, or among the capabilities the other was given
```

## R-OnAbort

From tests/surface/reject/R-retire-block-edge.weir.

```weir
// An abort to an outer handler escapes the `with` of a handler whose state holds a box, and with it the `on_abort` block
effect Db {
    fn log(m: Str);
}

handler DbLog for Db {
    fn log(m: Str) {
        event(m)
    }
}

#[on_abort = rollback]
struct Tx: linear {}

fn begin() -> Tx with Db {
    log("begin");
    Tx {}
}

fn commit(tx: Tx) with Db {
    log("commit");
    discard tx
}

fn rollback(tx: Tx) with Db {
    log("rollback");
    discard tx
}

struct N: forget {
    x: Int,
}

effect K {
    fn k();
}

handler Keep(b: Box<N>) for K with f: Free {
    fn k() {}
    finally {
        let b = self.b;
        destroy b
    }
}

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
  --> example.weir:51:45
   |
51 |             with k = Keep(new N { x: 1 }) { throw("x") }
   |                                             ^^^^^^^^^^
   = cleanup cannot unwind (handle the abort inside the block, or use a terminal capability)
note: in this `on_abort` block
  --> example.weir:49:32
   |
49 |         throw("boom") on_abort {
   |                                ^
...
52 |         };
   |         ^
```

## R-OverflowFact

From tests/surface/reject/R-overflow-wrapping-shift-amount.weir.

```weir
fn backoff(a: u64) -> u64 {
    if 1 <= a && a <= 3 { 50u64 << (a -% 1) } else { 0 }
}

fn main() -> u64 {
    backoff(3)
}
```

```text
error[R-OverflowFact]: `<<` without `Panic` is accepted only where facts prove it in range, and an
                       operand of `50u64 << (a -% 1)` may wrap (`+%`, `-%`), and no fact follows a
                       value that may
 --> example.weir:2:27
  |
2 |     if 1 <= a && a <= 3 { 50u64 << (a -% 1) } else { 0 }
  |                           ^^^^^^^^^^^^^^^^^
  = `a -% 1` may wrap, so no fact follows it, but the facts here keep `a - 1` in range, which they
    follow: write `a - 1`, which computes the same
help: write `a - 1`
  |
2 |     if 1 <= a && a <= 3 { 50u64 << (a - 1) } else { 0 }
  |                                      ~~~
```

## R-Owner

From tests/surface/reject/R-owner-dead-alloc.weir.

```weir
// A destroyed owner supplies no `alloc_ref` evidence
struct P: forget {
    x: Int,
}

fn main() -> Int with Alloc {
    let a = arena();
    destroy a;
    let l = alloc_ref(a, P { x: 1 });
    l.x
}
```

```text
error[R-Owner]: `a` no longer owns its region: it was destroyed or moved
 --> example.weir:9:23
  |
9 |     let l = alloc_ref(a, P { x: 1 });
  |                       ^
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
error[R-Path]: `op_openat` takes 3 operands, 2 given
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

fn main() with Alloc {
    let a = arena();
    let _r = alloc_ref(a, queue());
}
```

```text
error[R-RegionRef]: arena `a` runs no destructors and frees no boxes, and `Queue<_, _>` must be
                    destroyed (use `tracked_arena`, or `leak_ref` for a `forget` type)
 --> example.weir:6:14
  |
6 |     let _r = alloc_ref(a, queue());
  |              ^^^^^^^^^^^^^^^^^^^^^
```

## R-Residual

From tests/surface/reject/R-rt-diverge.weir.

```weir
// Unbounded recursion performs `diverge`, which `realtime` excludes.
fn spin() -> Int within realtime {
    spin() +% 1
}

fn main() -> Int {
    spin()
}
```

```text
error[R-Residual]: the residual row of `spin` contains `diverge`, which `realtime` excludes
 --> example.weir:3:5
  |
3 |     spin() +% 1
  |     ^^^^^^
note: `spin` runs within `realtime` here
 --> example.weir:2:25
  |
2 | fn spin() -> Int within realtime {
  |                         ^^^^^^^^
```

## R-ShapeStable

From tests/surface/reject/R-clone-iter-items-hold-self.weir.

```weir
use std::buf::Buf;
use std::clone::Clone;

struct Bag<T> {
    xs: Buf<T>,
}

impl<T: copy> Clone for Bag<T> {
    fn clone(&self) -> Bag<T> with Alloc {
        let ys = Buf::new();
        for x in self.xs.iter().copied() { ys.push(x) };
        Bag { xs: ys }
    }
}

fn main() -> Int with Alloc {
    let b = Bag { xs: Buf::new() };
    b.xs.push(1);
    let c = b.clone();
    c.xs.len().wrap::<Int>()
}
```

```text
error[R-ShapeStable]: the value of clause `clone`, the op result, borrows into an enum payload of
                      `*self`
  --> example.weir:12:9
   |
12 |         Bag { xs: ys }
   |         ^^^^^^^^^^^^^^
   = no write outside this code would end it when the variant changes; a value of type parameter `T`
     counts as holding a borrow unless its bound says `owned` (`copy` admits `&U`): declare
     `T: owned` (no borrow inside it, as Rust's `T: 'static`)
help: declare `T: copy + owned`: no value of `T` holds a borrow
   |
 8 | impl<T: copy + owned> Clone for Bag<T> {
   |             ++++++++
```

## R-SharedState

From tests/surface/reject/R-shared-state-cell-borrow.weir.

```weir
// R-SharedState clause 8 (decisions 8061, 8065): every clause of a `shared` handler may write a `mut` field in place, so none borrows it, even for a borrow that never leaves the clause; `get` reads it by copy (`self.n`) instead. As `Cell<T>` in Rust is read and replaced by value, never borrowed. A type rule: nothing writes `n` while `p` is held here, and no monitor fires.
effect Counter {
    fn get() -> Int;
    fn bump();
}

handler C(mut n: Int): shared for Counter {
    fn get() {
        let p = &self.n;
        *p
    }
    fn bump() {
        self.n = self.n +% 1;
    }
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
 --> example.weir:9:17
  |
9 |         let p = &self.n;
  |                 ^^^^^^^
  = read it by copy and write it by assignment or `replace`, or declare it without `mut` or the
    receiver exclusive
```

## R-Spawn

From tests/surface/reject/R-spawn-log-capture.weir.

```weir
use std::buf::{Buf};
use std::log::{Capture, Filter, Info, info};
use std::task::{Pool};

fn main() with Alloc, Reactor, Sys, Threads {
    let out: Buf<u8> = Buf::new();
    with Capture(&mut out, Info) { with Pool(slots(), 2, atomic(false)) { spawn(|| info("one")) } };
    with Capture(&mut out, Info) {
        with Filter(Info, "") { with Pool(slots(), 2, atomic(false)) { spawn(|| info("two")) } }
    }
}
```

```text
error[R-Spawn]: the child may start on another thread, and it captures `Capture`, a non-portable
                `std::log::Log` token (its handler has fields and an exclusive receiver; R-ShareCap)
 --> example.weir:7:75
  |
7 | ...tomic(false)) { spawn(|| info("one")) } };
  |                    ^^^^^^^^^^^^^^^^^^^^^

error[R-Spawn]: the child may start on another thread, and it captures `Filter`, a non-portable
                `std::log::Log` token (its fields, or a token it is given, may not change threads;
                R-ShareCap)
 --> example.weir:9:72
  |
9 |         with Filter(Info, "") { with Pool(slots(), 2, atomic(false)) { spawn(|| info("two")) } }
  |                                                                        ^^^^^^^^^^^^^^^^^^^^^
```

## R-Store

From tests/surface/reject/R-owned-cause-store-exit.weir.

```weir
struct Cell<T> {
    v: T,
}

impl<T> Cell<T> {
    fn fill(&mut self, mk: fn(&Int) -> T) {
        let x = 1;
        let _ = replace(&mut self.v, mk(&x));
    }
}

fn main() -> Int {
    let c = Cell { v: 0 };
    c.fill(|x| *x);
    c.v
}
```

```text
error[R-Store]: `Cell::fill` may store a borrow of `x` through parameter `self`, into storage that
                outlives the call
 --> example.weir:8:17
  |
8 |         let _ = replace(&mut self.v, mk(&x));
  |                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare
    `T: owned` (no borrow inside it, as Rust's `T: 'static`)
help: declare `T: owned`: no value of `T` holds a borrow
  |
5 | impl<T: owned> Cell<T> {
  |       +++++++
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

From tests/surface/reject/R-put-str-no-panic.weir.

```weir
fn main() -> usize {
    let b = [0u8; 8];
    b.put_str(0, "GET /x")
}
```

```text
error[S-Cap]: no `Panic` capability in scope
 --> example.weir:3:5
  |
3 |     b.put_str(0, "GET /x")
  |     ^^^^^^^^^^^^^^^^^^^^^^
help: add `Panic` to the row of `main`
  |
1 | fn main() -> usize with Panic {
  |                    +++++++++++
```

## S-Coherence

From tests/surface/reject/R-buf-inherent-impl-outside-std.weir.

```weir
use std::buf::{Buf};

impl<T> Buf<T> {
    fn head_of(&self) -> Option<&T> {
        if 0usize < self.len() { Some(&self[0usize]) } else { None }
    }
}

fn main() -> Int {
    0
}
```

```text
error[S-Coherence]: inherent `impl` must be written in the module of its type
 --> example.weir:3:1
  |
3 | impl<T> Buf<T> {
  | ^^^^^^^^^^^^^^^^
...
7 | }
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
    fn plain() {
        1
    }
    ..Shop
}

fn main() {}
```

```text
error[S-Forward]: `..Shop` cannot forward `name`
  --> example.weir:13:5
   |
13 |     ..Shop
   |     ^^^^^^
   = its result borrows the state of the handler that answers it, and a clause lends only its own
     handler's (core.md R-HandOut): write its clause, `fn name() { … }`

error[S-Forward]: `..Shop` cannot forward `each`
  --> example.weir:13:5
   |
13 |     ..Shop
   |     ^^^^^^
   = its parameter `f` is a callback, which a clause may call and not hand on (core.md R-NoReentry):
     write its clause, `fn each(f) { … }`

error[S-Forward]: `..Shop` cannot forward `work`
  --> example.weir:13:5
   |
13 |     ..Shop
   |     ^^^^^^
   = its parameter `f` is a `held` task, which a clause starts in a `Group` of its handler's own
     (core.md R-Held): write its clause, `fn work(f) { … }`

error[S-Forward]: `..Shop` cannot forward `stop`
  --> example.weir:13:5
   |
13 |     ..Shop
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

From tests/surface/reject/S-match-is-binder-used.weir.

```weir
fn f(a: Option<Int>, b: Int) -> Bool {
    a is Some(x) && x == b
}

fn main() -> Bool {
    f(None, 1)
}
```

```text
error[S-Match]: a pattern after `is` binds nothing, and `x` is a binder
 --> example.weir:2:15
  |
2 |     a is Some(x) && x == b
  |               ^
  = write `_`, compare a value with `==`, or take it with `if let`
```

## S-Module

From tests/surface/reject/R-module-missing.weir.

```weir
use nosuch;

fn main() -> Int {
    42
}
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
fn main() -> Int {
    nope[0]
}
```

```text
error[S-Name]: `nope` is not in scope
 --> example.weir:2:5
  |
2 |     nope[0]
  |     ^^^^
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

From tests/surface/reject/S-type-index-borrow-unknown-base.weir.

```weir
fn main() -> Int {
    let g = |y| &y[0];
    0
}
```

```text
error[S-Type]: the type of the indexed value must be known here: annotate it
 --> example.weir:2:17
  |
2 |     let g = |y| &y[0];
  |                 ^^^^^
```

## S-Unsafe

From tests/surface/reject/R-unsafe-surface-scope-end-drop.weir.

```weir
struct S: destruct {
    v: Int,
} drop {
    event("drop")
}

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
  --> example.weir:11:5
   |
11 |     }
   |     ^
   = write `destroy s` where it should end, or move it, so the destructions `unsafe` code runs are
     written in it
```

## S-Unwind

From tests/surface/reject/R-unwind-closure-move-before-abort.weir.

```weir
struct S {
    v: Int,
} drop {
    event("drop")
}

fn consume(s: S) -> Int {
    s.v
}

fn take_fn(f: fn() -> Int, x: Int) -> Int {
    f() +% x
}

fn fail() -> Int with Throw {
    throw("err")
}

fn main() -> Int with Throw {
    let a = S { v: 1 };
    take_fn(|| -> Int { consume(a) }, fail())
}
```

```text
error[S-Unwind]: bind the call that may abort before moving `a`
  --> example.weir:21:13
   |
21 |     take_fn(|| -> Int { consume(a) }, fail())
   |             ^^^^^^^^^^^^^^^^^^^^^^^^
```

## W-Abort

From tests/surface/reject/R-abort-tail-clause.weir.

```weir
// A `tail` clause cannot `abort`: only a `fallible` clause has an abort exit
effect Get {
    fn get() -> Int;
}

handler H for Get {
    fn get() {
        abort(1)
    }
}

fn main() -> Int {
    with g = H { g.get() }
}
```

```text
error[W-Abort]: `abort` is used only in `fallible` clauses
 --> example.weir:8:9
  |
8 |         abort(1)
  |         ^^^^^^^^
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
struct P: forget {
    x: Int,
}

const B: Box<P> = new P { x: 1 };

fn main() -> Int {
    1
}
```

```text
error[W-Const]: `B` has type `Box<P>`, which is not frozen
 --> example.weir:6:10
  |
6 | const B: Box<P> = new P { x: 1 };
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
        t = t +% apply(
            |x| {
                if x > 1 { break };
                Some(x)
            },
            i,
        ).unwrap_or(0);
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
  --> example.weir:22:24
   |
22 |             if x > 1 { continue };
   |                        ^^^^^^^^

error[W-Exit]: `break` is outside any `loop` in this body
  --> example.weir:16:28
   |
16 |                 if x > 1 { break };
   |                            ^^^^^
```

## W-ExplicitDrop

From tests/surface/reject/R-project-temporary-box.weir.

```weir
// Projecting `v` out of a fresh box drops the box, so its storage is never reclaimed by `free` (W-ExplicitDrop).
struct P: forget {
    v: Int,
}

fn main() -> Int with Alloc {
    (new P { v: 1 }).v
}
```

```text
error[W-ExplicitDrop]: `(new P { v: 1 }).v` reads `v` out of a temporary `Box<P> in heap` it never
                       binds, which drops the rest without `destroy`
 --> example.weir:7:5
  |
7 |     (new P { v: 1 }).v
  |     ^^^^^^^^^^^^^^^^^^
  = bind the value first (`let v = …;`), use `v` (`for x in &v`, `v.len()`), then destroy it
```

## W-FieldLoop

From tests/surface/reject/R-variant-lit-reflect-param.weir.

```weir
enum Colour: copy {
    R,
    G,
}

fn first<T: reflect>() -> Option<T> {
    comptime for v in variants::<T>() { return Some([v] {}) };
    None
}

fn main() -> Int {
    match first::<Colour>() {
        Some(_) => 1,
        None => 0,
    }
}
```

```text
error[W-FieldLoop]: `[v] {}` builds a variant with no payload field, but `T` is a type parameter,
                    and no bound promises its variants have no payload field
 --> example.weir:7:53
  |
7 |     comptime for v in variants::<T>() { return Some([v] {}) };
  |                                                     ^^^^^^
  = build it with `[v] { [f]: e }`
```

## W-FnValue

From tests/surface/reject/R-fnvalue-block-tail.weir.

```weir
// `let d = { c; g }` ends in callback `g`; the summary of closure `c`, an earlier statement, must not stand for it.
struct L: linear {
    x: Int,
}

fn run(g: fn()) {
    let c = || {};
    let d = {
        c;
        g
    };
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
  --> example.weir:8:5
   |
 8 |     let d = {
   |     ^^^^^^^^^
...
11 |     };
   |     ^^
   = bind a closure literal, or give `d` a boxed closure's type, `Box<dyn Fn(…) -> …>`

error[W-FnValue]: `d` is a fn value with no known summary
  --> example.weir:13:5
   |
13 |     d();
   |     ^^^
   = only closures bound by `let`, callback parameters and boxed closures (`Box<dyn Fn(…) -> …>`)
     can be called
```

## W-GuardMoved

From tests/surface/reject/R-guard-moved-no-abort.weir.

```weir
// A guarded expression that consumes the guard's value is rejected even when it cannot abort after the move.
struct Tok: linear {}

fn finish(t: Tok) {
    discard t
}

fn main() -> Int {
    let tok = Tok {};
    let n = {
        finish(tok);
        1
    } on_abort { finish(tok) };
    n
}
```

```text
error[W-GuardMoved]: a value consumed by this guard is moved by the guarded expression (type `Tok`)
  --> example.weir:10:13
   |
10 |     let n = {
   |             ^
...
13 |     } on_abort { finish(tok) };
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^
```

## W-Hole

From tests/surface/reject/R-coalesce-hole.weir.

```weir
fn main() -> Int {
    let o: Option<Int> = None;
    let p: Option<Int> = Some(1);
    let a = o ?? p ?? 2;
    let b = o ?? ?fallback;
    a +% b
}
```

```text
error[W-Hole]: `?fallback` is an unfilled hole
 --> example.weir:5:18
  |
5 |     let b = o ?? ?fallback;
  |                  ^^^^^^^^^
note: expected type: Int
 --> example.weir:5:18
  |
5 |     let b = o ?? ?fallback;
  |                  ^^^^^^^^^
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

From tests/surface/reject/R-tuple-field.weir.

```weir
fn main() -> Int {
    let t = (1, 2);
    t.2
}
```

```text
error[W-Name]: `std::tuple::Tuple2` has no field `.2`
 --> example.weir:3:5
  |
3 |     t.2
  |     ^^^
```

## W-Root

From tests/surface/reject/R-main-value-param.weir.

```weir
// `main` takes only capability parameters: the root supplies no values.
fn main(x: Int) -> Int {
    x
}
```

```text
error[W-Root]: `main` takes only capability parameters
 --> example.weir:2:9
  |
2 | fn main(x: Int) -> Int {
  |         ^^^^^^
```

## W-Type

From tests/surface/reject/R-surface-bits-method-int.weir.

```weir
fn main() -> Int {
    let x = 5.count_ones();
    x
}
```

```text
error[W-Type]: `count_ones` requires a fixed-width integer type, found `Int`
 --> example.weir:2:13
  |
2 |     let x = 5.count_ones();
  |             ^
```
