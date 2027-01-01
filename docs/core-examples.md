# Core W by example (the explicit core, not the language you write)

> **Looking for Weir as you write it?** That is the surface language (`.weir`): start with the
> [tutorial](tutorial.md) and the programs in [`examples/`](../examples/README.md). This page is
> about **Core W** (`.w`), the small explicit language every surface program elaborates to and
> the only one the checker judges: every capability is a written parameter and argument, every
> drop an explicit `destroy`. Read it to follow `weir elaborate`'s output, the rules of
> [core.md](core.md) or the corpus; you do not need it to write programs.

Every program below is complete Core W: save it as `ex.w` and run `weir run ex.w`. The block under each is its exact output (diagnostics go to stderr); `tests/examples.rs` keeps them so. Syntax: [`syntax.md`](syntax.md). More programs, each pinned to a rule: `tests/corpus/`; the hand-written Core W counterparts of the surface examples: [`examples/core/`](../examples/core/README.md).

## 1. Effect, handler, capability

An effect declares ops with control kinds; a handler implements them. `with` installs the handler and binds a capability token, passed to callees as an explicit argument.

```w
effect Log { tail op log(m: Str) -> Unit; }
handler Trace for Log { tail log(m: Str) { event(m) } }
fn greet[l: Log](n: Int) -> Int { l.log("hello"); n +% 1 }
fn main() -> Int { with l = Trace { greet[l](41) } }
```

```text
outcome: value 42
trace: hello
```

## 2. Handler state

Handler fields are instance state, initialised by the `with` arguments, reached through `self`.

```w
effect Counter { tail op tick() -> Int; }
handler Count(mut n: Int) for Counter { tail tick() { self.n = self.n +% 1; self.n } }
fn main() -> Int { with c = Count(0) { c.tick(); c.tick(); c.tick() } }
```

```text
outcome: value 3
trace:
```

## 3. Catching an error

`Throw.throw` is a `raise` op. Its clause runs after the body has unwound, and its value becomes the `with`'s value: the `+ 100` never runs.

```w
handler Recover for Throw { raise throw(m: Str) { event(m); 0 } }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("negative") } else { x } }
fn main() -> Int { with t = Recover { parse[t](0 -% 5) +% 100 } }
```

```text
outcome: value 0
trace: negative
```

## 4. Linear values across abort edges (R-Edge)

`Tx` is `linear`: it must be consumed explicitly. `step` takes an abort edge, so `tx`, live across the call, must be guarded.

```w
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn step[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad") } else { x } }
fn main[t: Throw]() -> Unit {
    with db = DbLog { let tx = begin[db](); let n = step[t](1); commit[db](tx) }
}
```

```text
error[R-Edge]: `step` may abort, and linear value `tx: Tx` is live and unguarded
 --> ex.w:8:53
  |
8 |     with db = DbLog { let tx = begin[db](); let n = step[t](1); commit[db](tx) }
  |                                                     ^^^^^^^^^^
```

The fix designates a canonical consumer and guards the call. `on_abort tx` is shorthand for `on_abort { rollback[db](tx) }`.

```w
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn step[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad") } else { x } }
fn main[t: Throw]() -> Unit {
    with db = DbLog {
        let tx = begin[db]();
        let n = step[t](0 -% 1) on_abort tx;
        commit[db](tx)
    }
}
```

```text
outcome: unwind "bad"
trace: begin, rollback
```

## 5. Explicit destruction during unwinding (W-ExplicitDrop)

Core W has no implicit drops: a `destruct` value live across an abort edge needs a guard that destroys it, and the normal path destroys it too.

```w
struct Guard: destruct {} drop { event("drop:guard") }
fn step[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad") } else if x == 0 { 0 } else { x } }
fn main[t: Throw]() -> Int {
    let g = Guard {};
    let n = step[t](0 -% 1) on_abort { destroy g };
    destroy g;
    n
}
```

```text
outcome: unwind "bad"
trace: drop:guard
```

## 6. Destructors with capabilities

A destructor's capabilities are declared on `drop[...]` and supplied at `destroy[...]`. What the destructor may do is the type's drop row (R-DropRow).

```w
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main() -> Unit {
    with fs = FsLog { let f = File { fd: 3 }; event("use"); destroy[fs] f }
}
```

```text
outcome: value ()
trace: use, close
```

## 7. Scratch region: owner vs activation (R-Owner)

`arena[al]()` creates a region owner backed by `al`; `with scratch { … }` activates it, making `scratch.alloc` available. The owner alone supplies `free`, so the box is destroyed *outside* the activation. `Box[_]` in `build`'s signature is the caller's ambient region, instantiated to `scratch`.

```w
struct Node: forget { v: Int }
fn build[a: Alloc](v: Int) -> Box[_] Node { new[a] Node { v: v } }
fn main[al: Alloc]() -> Int {
    let scratch = arena[al]();
    let n = with scratch { build[scratch.alloc](7) };
    let v = n.v;
    destroy n;
    v
}
```

```text
outcome: value 7
trace:
```

## 8. Allocation failure is handler policy

Root `Alloc` is infallible (`tail`). `Fallible` re-declares `alloc` at `fallible` kind over its backing capability; `abort(v)` leaves the clause and the whole `with` evaluates to `v`.

```w
struct V: forget { x: Int }
handler Fallible[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { if l.size > 0usize { abort(0 -% 1) } else { up.alloc(l) } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[alloc: Alloc]() -> Int {
    with f = Fallible[alloc] { let v = new[f] V { x: 1 }; let x = v.x; destroy v; x }
}
```

```text
outcome: value -1
trace:
```

## 9. Suspension and stored continuations

`park` is a `once` op, so its clause receives the continuation `k`. The scheduler stores it in its linear `Queue`; `finally` resumes it and consumes the empty queue.

```w
effect Park { once op park() -> Unit; }
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { event("parked"); push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    with s = Scheduler(queue()) { s.park(); event("resumed") }
}
```

```text
outcome: value ()
trace: parked, resumed
```

## 10. Real time: ground atoms and limit supply

`within realtime` limits what a function may do: `realtime` is `ground { halt } edges { A }`, so it admits any capability name and judges each capability by the clause row of the handler supplied for it. `cb` installs a pool whose clauses reach no ground atom, so it fits. `bad` is handed the root heap, whose clauses reach `heap` and `block`, outside the ground.

```w
use std::alloc::{bump_alloc};
struct Voice: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { if l.size > 16usize { abort(()) } else { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb() -> Unit within realtime { let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) { let v = new[p] Voice { id: 1 }; forget v } }
fn bad[a: Alloc, fr: Free]() -> Unit within realtime { let v = new[a] Voice { id: 1 }; destroy v }
fn main[a: Alloc, fr: Free]() -> Unit { cb(); bad[a, fr]() }
```

```text
error[R-BoundSupply]: `bad` runs within `realtime`, but the `Alloc` capability supplied for `a` has
                      clause row {heap, block, halt}
 --> ex.w:6:47
  |
6 | fn main[a: Alloc, fr: Free]() -> Unit { cb(); bad[a, fr]() }
  |                                               ^^^^^^^^^^^^
  = {heap, block} is not within `realtime`

error[R-BoundSupply]: `bad` runs within `realtime`, but the `Free` capability supplied for `fr` has
                      clause row {heap, block, halt}
 --> ex.w:6:47
  |
6 | fn main[a: Alloc, fr: Free]() -> Unit { cb(); bad[a, fr]() }
  |                                               ^^^^^^^^^^^^
  = {heap, block} is not within `realtime`
```

## 11. Retirement instead of destruction

Destroying a value in real-time code runs its destructor inside the limit; a `std::retire::Reclaimer` takes the intact value into a slot instead, and destroys it when `main` destroys the reclaimer, outside the callback. The reclaimer is made outside the callback too, because making it allocates its slots. Core W imports its methods as it imports `Buf`'s.

```w
use std::retire::{Reclaimer, Reclaimer::new as reclaimer_new, Reclaimer::retire_or_abort as retire_or_abort};
struct Patch: destruct { id: Int } drop { event("patch destroyed") }
fn cb[pr: Process](rc: &mut Reclaimer<Patch>, old: Patch) -> Unit within realtime {
    retire_or_abort<Patch>[pr](&mut *rc, old)
}
fn main[alloc: Alloc, pr: Process]() -> Unit {
    let rc = reclaimer_new<Patch>[alloc](4usize);
    cb[pr](&mut rc, Patch { id: 1 });
    event("callback returned");
    destroy rc
}
```

```text
outcome: value ()
trace: callback returned, patch destroyed
```

## 12. Data-race freedom: spawn vs migration

A task of std's `Pool` (`t.spawn(f)`) may run on another thread, so its captures must be portable (R-Spawn). `Rc` is not.

```w
use std::task::{Pool};
fn main[al: Alloc[heap], re: Reactor, sy: Sys, th: Threads]() -> Unit {
    let c = rc[al](1);
    with t = Pool[re, sy, th](slots[al](), 2usize, atomic<Bool>(false)) {
        t.spawn(|| -> Unit { let x = *c; () })
    }
}
```

```text
error[R-Spawn]: the child may start on another thread, and it captures non-portable
                `c: Rc[heap] Int`
 --> ex.w:5:9
  |
5 |         t.spawn(|| -> Unit { let x = *c; () })
  |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error[W-ExplicitDrop]: `c: Rc[heap] Int` reaches scope end without an explicit `destroy`
 --> ex.w:3:5
  |
3 |     let c = rc[al](1);
  |     ^^^^^^^^^^^^^^^^^^
note: the scope of `c` ends here
 --> ex.w:7:1
  |
7 | }
  | ^
```

A task may *create* non-portable state, but not hold it across a suspend under a `strict` executor (R-Migrate):

```w
use std::task::{Pool};
fn main[al: Alloc[heap], re: Reactor, sy: Sys, th: Threads]() -> Unit {
    with t = Pool[re, sy, th](slots[al](), 2usize, atomic<Bool>(false)) {
        t.spawn(|| -> Unit { let c = rc[al](1); t.yield_now(); let x = *c; () })
    }
}
```

```text
error[R-Migrate]: `t.yield_now` may suspend under the `strict` migrating handler of `t`, and the
                  suspension state holds non-portable `c: Rc[heap] Int`
 --> ex.w:4:49
  |
4 |         t.spawn(|| -> Unit { let c = rc[al](1); t.yield_now(); let x = *c; () })
  |                                                 ^^^^^^^^^^^^^

error[W-ExplicitDrop]: `t.yield_now` may abort, and needs-drop value `c: Rc[heap] Int` is live and
                       unguarded
 --> ex.w:4:49
  |
4 |         t.spawn(|| -> Unit { let c = rc[al](1); t.yield_now(); let x = *c; () })
  |                                                 ^^^^^^^^^^^^^

error[W-ExplicitDrop]: `c: Rc[heap] Int` reaches scope end without an explicit `destroy`
 --> ex.w:4:30
  |
4 |         t.spawn(|| -> Unit { let c = rc[al](1); t.yield_now(); let x = *c; () })
  |                              ^^^^^^^^^^^^^^^^^^
note: the scope of `c` ends here
 --> ex.w:4:79
  |
4 |         t.spawn(|| -> Unit { let c = rc[al](1); t.yield_now(); let x = *c; () })
  |                                                                               ^
```

Under a single-threaded executor (policy `any`) the same code, here the executor's body, is accepted:

```w
fn main[al: Alloc[heap], fr: Free[heap]]() -> Unit {
    with io = LocalExecutor {
        let c = rc[al](1); io.readable() on_abort { destroy c }; let x = *c; destroy c; event("done")
    }
}
```

```text
outcome: value ()
trace: done
```

## 13. A two-worker executor

`Pool` is a real executor: a continuation table (`Slots`) in handler state, device ops submitted through the root `Reactor` (`slot_submit`, reaped with `slot_reap`), and two workers started by `par` with the root `Threads` authority. `task(f)` turns `held` closures into continuations; only `Waker` keys cross between the device, tasks and workers, never continuations (R-ContCapture owners). The scheduler loops exit with `break`; `slot_next` answers a `Bool`, then `slot_take` hands over the continuation.

```w
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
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
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.readable(1); let o = fetch_add(&hits, 1, SeqCst); event("a") });
        ex.spawn(|| -> Unit {
            let w = ex.waker();
            ex.spawn(|| -> Unit { ex.wake(w) });
            ex.park(w);
            let o = fetch_add(&hits, 1, SeqCst);
            event("b")
        });
        ()
    };
    atomic_load(&hits, SeqCst)
}
```

```text
outcome: value 2
trace: b, a
```

`weir explore` runs every schedule within two preemptions: `value 2` on all 416 paths. Shared state changes through synchronised cells such as `hits`; a `shared` handler that writes its state plainly (`self.n = self.n + 1`) has an affine token, which no task may capture (R-SharedState):

```w
use std::task::{Pool};
effect Tick { tail op tick() -> Unit; }
handler Counter(mut n: Int) for Tick shared { tail tick() { self.n = self.n +% 1 } }
fn main[al: Alloc, re: Reactor, sy: Sys, th: Threads]() -> Unit {
    with c = Counter(0) {
        with t = Pool[re, sy, th](slots[al](), 2usize, atomic<Bool>(false)) {
            t.spawn(|| -> Unit { c.tick() });
            c.tick()
        }
    }
}
```

```text
error[R-Spawn]: the child may start on another thread, and it captures `c`, a non-portable `Tick`
                token (its clauses write its state plainly; R-ShareCap, R-SharedState)
 --> ex.w:7:13
  |
7 |             t.spawn(|| -> Unit { c.tick() });
  |             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

## 14. Long-lived services own their capabilities

A long-lived object is a handler whose owned capabilities are its Δ_inst: `ConnPool` binds logger `lg` and allocator `a` once, where `main` installs it around the executor; callers hold only the token `db`. A token goes wherever its task goes, so to cross workers (a task of a `cross` executor or a `strict` suspension) it must be portable: a `shared` handler whose state and Δ_inst tokens are portable and whose clauses change state only through synchronised cells (R-ShareCap, R-SharedState). A helper that holds the token across a suspension declares `portable` on it; without it, inference blames the executor and narrows `t` to `any`.

```w
use std::task::{Tasks, Pool};
effect Log { tail op log(m: Str) -> Unit; }
handler Trace for Log shared { tail log(m: Str) { event(m) } }
effect Conns { tail op get() -> Int; tail op put(c: Int) -> Unit; }
handler ConnPool[lg: Log, a: Alloc](next: Atomic[Int], open: Atomic[Int]) for Conns shared {
    tail get() { alloc_raw<Int>[a](1usize); let o = fetch_add(&self.open, 1, SeqCst); lg.log("get"); fetch_add(&self.next, 1, SeqCst) }
    tail put(c: Int) { let o = fetch_add(&self.open, 0 -% 1, SeqCst); lg.log("put") }
}
fn serve[db: Conns portable, t: Tasks]() -> Unit { let c = db.get(); t.yield_now(); db.put(c) }
fn main[a: Alloc, re: Reactor, sy: Sys, th: Threads]() -> Unit {
    with lg = Trace {
        with db = ConnPool[lg, a](atomic(1), atomic(0)) {
            with t = Pool[re, sy, th](slots[a](), 2usize, atomic<Bool>(false)) {
                t.spawn(|| -> Unit { serve[db, t]() });
                t.spawn(|| -> Unit { serve[db, t]() })
            }
        }
    }
}
```

```text
outcome: value ()
trace: get, get, put, put
```

`weir explore` gives `value ()` on all 310 paths; on §13's hand-written two-worker `Pool` the same pool is corpus case `A-exec-conn-pool`: `value 3` on all 898 explored paths. A plain `self.next = id + 1`, or an exclusive `Trace` in its Δ_inst, makes the token affine (R-Spawn, R-Migrate).

## 15. Sum types, `match` and shape-stable shared mutation

An `enum` has the same destruction and mode attributes as a `struct`, and is homed when its variant payloads mention `home` (`Link` below is `Link[a]`). `match` inspects an enum by value (`match e`), by shared borrow (`match &p`) or by exclusive borrow (`match &mut p`), and must cover every variant once (W-Match). `destroy` on an enum runs the glue of the active variant's payloads only.

```w
enum Link: forget copy { Next(Ref[home] Node), Nil }
struct Node: forget copy { val: Int, next: Link }
fn sum(n: Ref[_] Node) -> Int {
    let rest = match n.next {
        Next(next) => sum(next),
        Nil => 0,
    };
    n.val +% rest
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n3 = alloc_ref(a, Node { val: 30, next: Nil });
    let n2 = alloc_ref(a, Node { val: 20, next: Next(n3) });
    let n1 = alloc_ref(a, Node { val: 10, next: Next(n2) });
    match &n2.next { Next(_) => n2.val = 25, Nil => () };
    sum(n1)
}
```

```text
outcome: value 65
trace:
```

A `Ref[r]` target is written in place, by assignment or by a built-in that writes an operand, and no `&mut` is made of it, since every copy of the handle reaches it (W-Type clause 20): `match &mut n2.next` above would be rejected. An `&mut` a payload holds is a shared borrow there, which nothing writes through (W-Type clause 15). Through a non-unique path (a `Ref[r]`, or `self` in a `shared` handler clause), an enum place is read or replaced whole, never borrowed into (R-ShapeStable), so a shared write cannot change the variant out from under a payload borrow:

```w
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    match &c.slot { Full(p) => { c.slot = Empty; *p }, Empty => 0 }
}
```

```text
error[R-ShapeStable]: cannot borrow into an enum payload through a non-unique path (a `Ref[r]`, or
                      `shared` handler state)
 --> ex.w:6:21
  |
6 |     match &c.slot { Full(p) => { c.slot = Empty; *p }, Empty => 0 }
  |                     ^^^^
  = another alias could change the variant
```

## 16. Structured exits: `return`, `break`, `continue` and labels

`return`, `break` and `continue` are expressions of type `!` (W-Exit). Unlike aborts, they are not A edges and run no `on_abort` guards (every live value owed destruction must be destroyed before the exit, W-ExplicitDrop); crossing a `with` still runs its `finally`. A loop's type is the join of the values of the `break`s targeting it.

Core W has no `while` and no `let mut`: a loop is `loop { if c { break () } else { () }; … }`, and every local is assignable.

```w
effect Scope { tail op ping() -> Unit; }
handler Log for Scope {
    tail ping() { event("ping") }
    finally { event("finally") }
}
fn search(limit: Int) -> Int {
    if limit <= 0 { return 0 } else { () };
    let i = 0;
    loop 'outer {
        i = i +% 1;
        if i == 2 { continue 'outer } else { () };
        with s = Log {
            s.ping();
            if i >= limit { break 'outer i +% 10 } else { () }
        }
    }
}
fn main() -> Int { search(3) }
```

```text
outcome: value 13
trace: ping, finally, ping, finally
```

## 17. Parametric polymorphism: type bounds, capability passing and `drops`

Type parameters carry destruction, `copy`, `portable`, `fix` and `drops {…}` bounds (R-TypeBound). Bounded polymorphism is capability passing (`[o: Ord<T>]`), and `destroy[caps] x` on an abstract `x: T` supplies a pool of capabilities matching `T`'s `drops` bound (R-DropRow). Generic types (`Option<T>`, `Result<T, E>`) have structural kinds: `Option<Int>` is `forget`, while `Option<File>` is `destruct`.

```w
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
effect Fs { tail op close(fd: Int) -> Unit; }
handler IntOrd for Ord<Int> { tail cmp(a: &Int, b: &Int) { *a -% *b } }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn min_val<T: copy>[o: Ord<T>](a: T, b: T) -> T {
    if o.cmp(&a, &b) <= 0 { a } else { b }
}
fn take_or_drop<T: drops {fs}>[fs: Fs](x: T, keep: Bool) -> Option<Int> {
    if keep { destroy[fs] x; Some<Int>(1) } else { destroy[fs] x; None<Int> }
}
fn main() -> Int {
    let m = with o = IntOrd { min_val<Int>[o](9, 4) };
    let bonus = with fs = FsLog {
        match take_or_drop<File>[fs](File { fd: m }, false) {
            Some(n) => n,
            None => 0,
        }
    };
    m +% bonus
}
```

```text
outcome: value 4
trace: close
```

## 18. Fixed-width integers, conversions and panic sites

Fixed-width integers (`i8`…`i64`, `isize`, `u8`…`u64`, `usize`) trap on overflow and zero divisors by performing `panic` on an explicit `Panic` capability (`add[p]`, `sub[p]`, `mul[p]`, `div[p]`, `rem[p]`, `unwrap<T>[p]`, `expect<T>[p]`; R-PanicSite). Wrapping (`+%`, `-%`, `*%`), saturating (`saturating_*`), checked (`checked_*` returning `Option<T>`) and conversion built-ins (`from<S, D>`, `try_from<S, D>`, `wrap<S, D>`, `sat<S, D>`; R-Convert) perform nothing, so `checksum` has an empty capability row.

```w
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0u8 }
}
pub fn checksum(a: u8, b: u8) -> u32 {
    from<u8, u32>(a) +% from<u8, u32>(b)
}
fn main() -> u32 {
    let trapped = with p = CatchPanic { add[p](250u8, 10u8) };
    let clamped = match checked_add(250u8, 10u8) {
        Some(v) => v,
        None => sat<u16, u8>(300u16),
    };
    checksum(trapped, clamped)
}
```

```text
outcome: value 255
trace: integer overflow
```

## 19. Region parameters, signature origins, `heap`, `caller` and region-polymorphic callbacks

Functions and handlers declare region parameters `<r: region>` and index their `Alloc[r]`/`Free[r]` capabilities by the region they serve (R-Home, R-Owner). A returned borrow may declare the parameter places it borrows from (`-> &{a} Int`, R-Escape). In `main`, `_` is `heap`; elsewhere, `heap` is reachable only through a capability serving `heap`, and `caller` names the caller's ambient region inside a body even inside `with scratch { … }`. A callback type `for<r: region> fn[a: Alloc[r]](…) -> …` is instantiated at a fresh region per call.

```w
struct Resp: forget { status: Int, body: Ref[home] Int }
struct Blob: forget { n: Int }
fn first(a: &Int, b: &Int) -> &{a} Int { a }
fn emit<o: region>[a: Alloc[o]](v: &Resp[caller]) -> Box[o] Blob {
    new[a] Blob { n: v.status +% *v.body }
}
fn respond<b: region>[al: Alloc[b]](resp: &Resp[caller]) -> Int {
    let scratch = arena[al]();
    let total = with scratch {
        let buf = emit[scratch.alloc](resp);
        let n = buf.n;
        destroy buf;
        n
    };
    event("write");
    total
}
fn with_req[al: Alloc[heap]](route: for<r: region> fn[a: Alloc[r]](Int) -> Box[r] Blob) -> Int {
    let req_arena = arena[al]();
    with req_arena {
        let b = route[req_arena.alloc](7);
        let n = b.n;
        destroy b;
        n
    }
}
fn main[al: Alloc]() -> Int {
    let keep = 200;
    let p = { let tmp = 999; first(&keep, &tmp) };
    let r_arena = arena[al]();
    let r = Resp { status: *p, body: alloc_ref(r_arena, 5) };
    let extra = with_req[al](for<r: region>[a: Alloc[r]] |x: Int| -> Box[r] Blob {
        new[a] Blob { n: x }
    });
    respond[al](&r) +% extra
}
```

```text
outcome: value 212
trace: write
```

## 20. Typed errors: `Throw<E>` and `Result<T, E>`

The prelude's `Throw<E: linear = Str>` is parameterised by its error payload `E`: a handler for `Throw<ParseError>` catches `t.throw(e)` and turns it into `Result<T, ParseError>`.

```w
enum ParseError: forget copy { BadDigit(u8), Overflow }
handler OverflowThrows[t: Throw<ParseError>] for Panic {
    raise panic(m: Str) { t.throw(Overflow) }
}
handler CatchParse<T: linear> for Throw<ParseError> {
    raise throw(e: ParseError) { Err<T, ParseError>(e) }
}
fn parse_two[t: Throw<ParseError>](d0: u8, d1: u8) -> u8 {
    if d0 > 9u8 { t.throw(BadDigit(d0)) } else { () };
    if d1 > 9u8 { t.throw(BadDigit(d1)) } else { () };
    with p = OverflowThrows[t] { add[p](mul[p](d0, 10u8), d1) }
}
fn run_parse(d0: u8, d1: u8) -> u8 {
    let res = with t = CatchParse<u8> {
        Ok<u8, ParseError>(parse_two[t](d0, d1))
    };
    match res {
        Ok(v) => { event("ok"); v },
        Err(e) => match e {
            BadDigit(b) => { event("bad-digit"); b },
            Overflow => { event("overflow"); 0u8 },
        },
    }
}
fn main() -> u8 {
    run_parse(4u8, 2u8) +% (run_parse(1u8, 99u8) -% 99u8)
}
```

```text
outcome: value 42
trace: ok, bad-digit
```

## 21. Atomics with orderings, `Mutex[T]` and portable callbacks

`Atomic[T]` (`T` an integer or `Bool`) takes compile-time `Ordering` constants (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`; R-AtomicOrd); `compare_exchange` returns `Result<T, T>`. `Mutex[T]` is a synchronised cell whose contents are reachable only inside `l.with_lock(&m, |p: &mut T| -> U { … })` on a `Lock` capability, where the callback's envelope is at most `{A}` (R-LockEnvelope). A callback parameter declared `portable` (`route: fn(Int) -> Int within edges {A} portable`) has its captures checked by R-Spawn at the call site, so the callee may hold it across a `strict` migration and run it in a task (design decision 47). The task depends on what `route` captures, so a `pub` callee's bound says its executor is installed inside it: `inside(c, route)` (R-Held clause 10).

```w
use std::task::{Tasks, Pool};
effect Cache { tail op record(v: Int) -> Int; }
handler Store[l: Lock](sum: Mutex[Int], hits: Atomic[Int]) for Cache shared {
    tail record(v: Int) {
        let n = fetch_add(&self.hits, 1, AcqRel);
        l.with_lock(&self.sum, |s: &mut Int| -> Int {
            *s = *s +% v +% n;
            *s
        })
    }
}
pub fn dispatch[c: Cache portable quiet, t: Tasks portable migrates cross inside(c, route)](
    route: fn(Int) -> Int within edges {A} portable,
) -> Int {
    t.spawn(|| -> Unit {
        let r = c.record(route(10));
        event("worker")
    });
    t.yield_now();
    event("main");
    c.record(route(20))
}
fn main[l: Lock, al: Alloc, re: Reactor, sy: Sys, th: Threads]() -> Int {
    let base = 5;
    let out = atomic(0);
    with c = Store[l](mutex(0), atomic(1)) {
        with t = Pool[re, sy, th](slots[al](), 2usize, atomic<Bool>(false)) {
            t.spawn(|| -> Unit {
                let r = dispatch[c, t](|x: Int| -> Int { x +% base });
                atomic_store(&out, r, SeqCst)
            })
        }
    };
    atomic_load(&out, SeqCst)
}
```

```text
outcome: value 43
trace: worker, main
```

## 22. Generation-checked pool regions: `pool[c]()`, `Gen[r] T` and `R-GenCheck`

A `Pool` region (`pool[c]()`) frees individual nodes while keeping safe shared handles (`Gen[r] T`: 64-bit `(u32 slot, u32 generation)`, `copy` and `forget`; design decisions 46, 55). `gen_new(p, v)` allocates a node, `gen_get[pa](g)` copies a `copy` value out, `gen_set[pa](g, v)` replaces a node whole and returns its old value, `gen_free[pa](p, g)` moves a node out and bumps the slot's generation so freed slots are reused without ABA, and `gen_live(p, g)` probes liveness without panicking; dereferencing or freeing a stale handle performs `pa.panic` (R-GenCheck). Destroying `p` runs the drop glue of any nodes still live in `p` in reverse allocation order.

```w
struct Node: forget copy {
    key: Int,
    prev: Option<Gen[home] Node>,
    next: Option<Gen[home] Node>,
}
fn unlink<r: region>[pa: Panic](
    g: Gen[r] Node,
    head: &mut Option<Gen[r] Node>,
    tail: &mut Option<Gen[r] Node>,
) -> Node[r] {
    let cur = gen_get[pa](g);
    match cur.prev {
        Some(pr) => {
            let pv = gen_get[pa](pr);
            let _ = gen_set[pa](pr, Node { key: pv.key, prev: pv.prev, next: cur.next });
            ()
        },
        None => *head = cur.next,
    };
    match cur.next {
        Some(nx) => {
            let nv = gen_get[pa](nx);
            let _ = gen_set[pa](nx, Node { key: nv.key, prev: cur.prev, next: nv.next });
            ()
        },
        None => *tail = cur.prev,
    };
    Node { key: cur.key, prev: None<Gen[r] Node>, next: None<Gen[r] Node> }
}
fn push_front<r: region>[pa: Panic](
    g: Gen[r] Node,
    key: Int,
    head: &mut Option<Gen[r] Node>,
    tail: &mut Option<Gen[r] Node>,
) -> Unit {
    let old_head = *head;
    let _ = gen_set[pa](g, Node { key: key, prev: None<Gen[r] Node>, next: old_head });
    match old_head {
        Some(oh) => {
            let ohv = gen_get[pa](oh);
            let _ = gen_set[pa](oh, Node { key: ohv.key, prev: Some<Gen[r] Node>(g), next: ohv.next });
            ()
        },
        None => *tail = Some<Gen[r] Node>(g),
    };
    *head = Some<Gen[r] Node>(g)
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let head = None<Gen[p] Node>;
    let tail = None<Gen[p] Node>;
    let n1 = gen_new(p, Node { key: 1, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n1, 1, &mut head, &mut tail);
    let n2 = gen_new(p, Node { key: 2, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n2, 2, &mut head, &mut tail);
    let n3 = gen_new(p, Node { key: 3, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n3, 3, &mut head, &mut tail);
    let _ = unlink[pn](n2, &mut head, &mut tail);
    push_front[pn](n2, 2, &mut head, &mut tail);
    let _ = unlink[pn](n1, &mut head, &mut tail);
    let evicted = gen_free[pn](p, n1);
    if evicted.key == 1 {
        if gen_live(p, n1) { () } else { event("evict_1") }
    } else {
        ()
    };
    let n4 = gen_new(p, Node { key: 4, prev: None<Gen[p] Node>, next: None<Gen[p] Node> });
    push_front[pn](n4, 4, &mut head, &mut tail);
    let h = unwrap<Gen[p] Node>[pn](head);
    let t = unwrap<Gen[p] Node>[pn](tail);
    let res = gen_get[pn](h).key *% 10 +% gen_get[pn](t).key;
    destroy p;
    res
}
```

```text
outcome: value 43
trace: evict_1
```

## 23. Facts, buffers and slices

A `Buf<T>` is a growable buffer in a region. `buf_push` grows it (it needs an `Alloc`, which frees too), and `buf_get` reads an element. `buf_get` needs `i < v.len`: a dominating `if` supplies that fact, and `first` below declares `requires 0usize < v.len`, which its caller must establish. A `requires` clause is part of the function's signature, and the checker discharges it at every call.

```w
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn fill[a: Alloc](v: &mut Buf<Int>, n: usize) -> Unit {
    let i = 0usize;
    loop {
        if i < n { buf_push<Int>[a](&mut *v, 3); i = add_proved(i, 1usize); } else { break () }
    }
}
fn first(v: &Buf<Int>) -> Int requires 0usize < v.len { buf_get<Int>(v, 0usize) }
fn sum(v: &Buf<Int>) -> Int {
    let s = 0;
    let j = 0usize;
    loop {
        if j < v.len { s = s +% buf_get<Int>(v, j); j = add_proved(j, 1usize); } else { break () }
    };
    s
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    fill[a](&mut v, 5usize);
    let r = if 0usize < v.len { first(&v) +% sum(&v) } else { 0 };
    destroy[f] v;
    r
}
```

```text
outcome: value 18
trace:
```

`fill` pushes five elements into a buffer that starts with capacity 1, so the buffer grows several times. `sum` reads each element under the loop's own `j < v.len`. The `if` in `main` discharges `first`'s `requires`.

A `&mut Slice` view lends a range of a buffer without copying it. `buf_slice_mut` lends elements `lo..hi` for writing and `buf_slice` lends them for reading; `s.len` is a fact, so `slice_get` needs no `Panic`. Two views of disjoint ranges may be handed to two threads at once (see `examples/core/forkjoin.w`); overlapping ones are rejected (R-Spawn).

```w
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice, Buf::slice_mut as buf_slice_mut};
use std::slice::{index as slice_get, index_mut as slice_ref_mut};
fn sum_view(s: &Slice Int) -> Int {
    let i = 0usize;
    let t = 0;
    loop {
        if i < s.len {
            t = t +% slice_get<Int>(s, i);
            i = add_proved(i, 1usize);
        } else { break () }
    };
    t
}
fn fill_view(s: &mut Slice Int, x: Int) -> Unit {
    let i = 0usize;
    loop {
        if i < s.len {
            let e = slice_ref_mut<Int>(&mut *s, i);
            *e = x;
            i = add_proved(i, 1usize);
        } else { break () }
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    if 4usize <= v.len { fill_view(buf_slice_mut<Int>(&mut v, 1usize, 3usize), 9) } else { () };
    let r = if 3usize <= v.len { sum_view(buf_slice<Int>(&v, 1usize, 3usize)) } else { 0 };
    destroy[f] v;
    r
}
```

```text
outcome: value 18
trace:
```

The view covers elements 1 and 2, so `fill_view` writes 9 into both, and the buffer keeps 1 and 4 at its ends. `sum_view` reads the same two slots: 9 + 9 = 18.

## 24. `unsafe` and raw pointers

`Ptr[r] T` is a raw pointer into region `r`. `alloc_raw`, `ptr_offset`, `ptr_read`, `ptr_write` and `free_raw` may only run inside `unsafe { }` (R-UnsafeScope). The checker trusts the code inside an `unsafe` block, so it does not check what the block does with the pointer. The prelude's `Buf` states its contract as `requires i < v.len`, and its `unsafe` code relies on that contract.

```w
fn put(p: Ptr[heap] Int, i: usize, x: Int) -> Unit {
    unsafe { ptr_write(ptr_offset(p, i), x) }
}
fn get(p: Ptr[heap] Int, i: usize) -> Int {
    unsafe { ptr_read(ptr_offset(p, i)) }
}
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[al](3usize);
    put(p, 0usize, 1);
    put(p, 1usize, 2);
    put(p, 2usize, 3);
    let r = get(p, 0usize) +% get(p, 1usize) +% get(p, 2usize);
    unsafe { free_raw[f](p, 3usize) };
    r
}
```

```text
outcome: value 6
trace:
```

The checker cannot see which slots were written, and `get` and `put` are unsound safe wrappers: their signatures promise that any `i` is fine, but the body reads or writes whatever slot `i` names. This is exactly what the `raw` monitor exists for. This program writes all three slots before it reads them. The next one reads a slot it never wrote:

```w
fn get(p: Ptr[heap] Int, i: usize) -> Int {
    unsafe { ptr_read(ptr_offset(p, i)) }
}
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[al](2usize);
    let r = get(p, 1usize);
    unsafe { free_raw[f](p, 2usize) };
    r
}
```

```text
violation[raw]: `ptr_read` of an uninitialised slot at 2:37
trace:
```

The program checks, so the mistake surfaces only at run time. The `raw` monitor reports the read of slot 1 and the run stops with exit status 3. `weir run --unchecked` reports the same violation.
