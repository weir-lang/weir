// Thirteen plausible bugs. Weir rejects every one before the program runs.
// Bugs 7-10 are shapes from counterexamples.org (https://counterexamples.org).
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::slice_mut as buf_slice_mut};
use std::slice::{index_mut as slice_ref_mut};
use std::task::{Tasks, Pool, Scope};

effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn transfer[t: Throw](amount: Int) -> Int { if amount > 100 { t.throw("no funds") } else { amount } }

// Bug 1: an exception between begin and commit leaks the open transaction.
handler Fail for Throw { raise throw(m: Str) { event(m) } }
fn leaky[db: Db]() -> Unit {
    with t = Fail {
        let tx = begin[db]();
        let n = transfer[t](500);
        commit[db](tx)
    }
}

// Bug 2: forgot to commit on one branch.
fn forgetful[db: Db](ok: Bool) -> Unit {
    let tx = begin[db]();
    if ok { commit[db](tx) } else { () }
}

// Bug 3: a data race. `Rc` is not thread-safe, and this task may run on another thread.
fn racy[a: Alloc, t: Tasks portable migrates cross]() -> Unit {
    let shared = rc[a](1);
    t.spawn(move(shared on_abort { destroy shared }) || -> Unit {
        let x = *shared;
        destroy shared
    })
}

// Bug 4: an audio callback must not touch the heap allocator (it may block).
struct Voice: forget { id: Int }
fn audio_callback[a: Alloc, fr: Free]() -> Unit within realtime {
    let v = new[a] Voice { id: 1 };
    destroy v
}

// Bug 5: resuming a one-shot continuation twice.
effect Park { once op park() -> Unit; }
handler Twice[al: Alloc] for Park { once park() cont k { resume k(()); resume k(()) } }

// Bug 6: two threads update one pool node. `Gen` handles are copies, and every copy
// reaches the same slot, so this races without a lock (kvd.w keeps its table in a `Mutex`).
struct Entry: forget copy { hits: Int }
fn shared_pool[a: Alloc, pn: Panic, t: Tasks portable migrates cross]() -> Unit {
    let p = pool[a]();
    let g = gen_new(p, Entry { hits: 0 });
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { gen_set[pn](g, Entry { hits: 1 }); });
        gen_set[pn](g, Entry { hits: 2 });
    };
    destroy p
}

// Bug 7: evicting a cache slot while a borrow into its value is live
// (counterexamples.org, "Mutable matching"). `v` points into `Full`'s payload.
enum Slot: forget copy { Empty, Full(Int) }
fn evict(s: &mut Slot) -> Unit { *s = Empty }
fn stale(s: &mut Slot) -> Int {
    match &mut *s { Full(v) => { evict(s); *v }, Empty => 0 }
}

// Bug 8: a background task reads a request buffer its spawner frees first
// ("Scope escape"): the task runs until the scope's `with` ends.
struct Request: forget { len: Int }
fn background[a: Alloc, t: Tasks portable migrates cross]() -> Unit {
    let buf = arena[a]();
    let req = alloc_ref(buf, Request { len: 3 });
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { let l = req.len; });
        destroy buf
    }
}

// Bug 9: a generic helper copies its argument into two threads
// ("Polymorphic references"); at `&mut Int` both copies write one counter.
fn twice<T: copy portable>[t: Tasks portable migrates cross](x: T, f: fn(T) -> Unit portable) -> Unit {
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { f(x) });
        f(x)
    }
}
fn count_twice[t: Tasks portable migrates cross]() -> Int {
    let hits = 0;
    twice<&mut Int>[t](&mut hits, |h: &mut Int| -> Unit { *h = *h +% 1 });
    hits
}

// Bug 10: a destructor closes a field, then reads it through an earlier borrow
// ("Objects under construction", run backwards).
struct Conn: destruct { fd: Int } drop { event("close") }
struct Client: destruct { conn: Conn, id: Int } drop {
    let c = &self.conn;
    let closing = self.conn;
    destroy closing;
    let fd = c.fd;
}

// Bug 11: two `&mut` views overlap at element 2 (`0..3` and `2..4`), and each goes to its own
// task: the second view ends the first's exclusive loan, and both tasks may write element 2 (R-Loan, R-Spawn). Disjoint views are the shape of forkjoin.w.
fn fill_view(s: &mut Slice Int) -> Unit {
    let i = 0usize;
    loop {
        if i < s.len { let e = slice_ref_mut<Int>(&mut *s, i); *e = 1; i = add_proved(i, 1); } else { break () }
    }
}
fn overlapping[a: Alloc, f: Free, t: Tasks portable migrates cross]() -> Unit {
    let v = buf_with_capacity<Int>[a](4);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    if 4usize <= v.len {
        let lo = buf_slice_mut<Int>(&mut v, 0, 3);
        let hi = buf_slice_mut<Int>(&mut v, 2, 4);
        with ns = Scope[t](t.open()) {
            ns.fork(|| -> Unit { fill_view(lo) });
            ns.fork(|| -> Unit { fill_view(hi) })
        }
    } else { () };
    destroy[f] v
}

// Bug 12: an element borrow `e` into a buffer, then a push that may move its storage (R-Escape).
fn grown[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1);
    buf_push<Int>[a](&mut v, 10);
    let r = if 0usize < v.len {
        let e = buf_ref<Int>(&v, 0usize);
        buf_push<Int>[a](&mut v, 20);
        *e
    } else { 0 };
    destroy[f] v;
    r
}

// Bug 13: a write breaks the invariant `lo <= hi` that every reader of a `Span` relies on (R-Invariant).
struct Span: forget copy invariant lo <= hi { lo: usize, hi: usize }
fn clobber(s: &mut Span) -> Unit { s.hi = 0 }

fn main[a: Alloc, fr: Free, pn: Panic, re: Reactor, sy: Sys, th: Threads]() -> Unit {
    with db = DbLog { leaky[db](); forgetful[db](true) };
    audio_callback[a, fr]();
    with p = Twice[a] { p.park() };
    let slot = Full(4);
    let v = stale(&mut slot);
    with t = Pool[re, sy, th](slots[a](), 2usize, atomic<Bool>(false)) {
        racy[a, t]();
        shared_pool[a, pn, t]();
        background[a, t]();
        let hits = count_twice[t]();
        overlapping[a, fr, t]()
    };
    let g = grown[a, fr]();
    let s = Span { lo: 1, hi: 5 };
    clobber(&mut s);
    let c = Client { conn: Conn { fd: 3 }, id: 1 };
    destroy c
}

// `weir run examples/core/bugs.w` prints:
//> error[R-Edge]: `transfer` may abort, and linear value `tx: Tx` is live and unguarded
//>   --> examples/core/bugs.w:21:17
//>    |
//> 21 |         let n = transfer[t](500);
//>    |                 ^^^^^^^^^^^^^^^^
//>
//> error[R-Linear]: `tx: Tx` is consumed on only one of the paths that join here
//>   --> examples/core/bugs.w:29:5
//>    |
//> 29 |     if ok { commit[db](tx) } else { () }
//>    |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: `tx` is bound here
//>   --> examples/core/bugs.w:28:5
//>    |
//> 28 |     let tx = begin[db]();
//>    |     ^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Spawn]: the child may start on another thread, and it captures non-portable
//>                 `shared: Rc[_] Int`
//>   --> examples/core/bugs.w:35:5
//>    |
//> 35 |     t.spawn(move(shared on_abort { destroy shared }) || -> Unit {
//>    |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> ...
//> 38 |     })
//>    |     ^^
//>
//> error[R-Spawn]: the child may start on another thread, and it writes captured `g`, `p`, which the
//>                 parent and its siblings share
//>   --> examples/core/bugs.w:59:9
//>    |
//> 59 |         n.fork(|| -> Unit { gen_set[pn](g, Entry { hits: 1 }); });
//>    |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>    = a data race
//>
//> error[R-Spawn]: this writes storage of region `p`, which a cross-thread child reaches through a
//>                 handle it captures
//>   --> examples/core/bugs.w:60:9
//>    |
//> 60 |         gen_set[pn](g, Entry { hits: 2 });
//>    |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: held from here until the `with` that runs it ends
//>   --> examples/core/bugs.w:59:16
//>    |
//> 59 |         n.fork(|| -> Unit { gen_set[pn](g, Entry { hits: 1 }); });
//>    |                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Loan]: `v` holds the exclusive loan `&mut *s`, ended by the call of `evict`, which writes
//>                through argument 1
//>   --> examples/core/bugs.w:70:45
//>    |
//> 70 |     match &mut *s { Full(v) => { evict(s); *v }, Empty => 0 }
//>    |                                             ^
//>    = while a borrow is live, nothing else borrows its place `&mut` or writes it
//> note: the loan is taken here
//>   --> examples/core/bugs.w:70:16
//>    |
//> 70 |     match &mut *s { Full(v) => { evict(s); *v }, Empty => 0 }
//>    |                ^^
//> note: and ended here
//>   --> examples/core/bugs.w:70:34
//>    |
//> 70 |     match &mut *s { Full(v) => { evict(s); *v }, Empty => 0 }
//>    |                                  ^^^^^^^^
//>
//> error[R-Escape]: `<held task>` depends on `buf`, which has been moved or destroyed
//>   --> examples/core/bugs.w:82:5
//>    |
//> 82 |     }
//>    |     ^
//> note: held from here until the `with` that runs it ends
//>   --> examples/core/bugs.w:80:16
//>    |
//> 80 |         n.fork(|| -> Unit { let l = req.len; });
//>    |                ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-TypeBound]: `&mut Int` reaches an `&mut`, which `T: copy` of `twice` does not admit
//>   --> examples/core/bugs.w:95:11
//>    |
//> 95 |     twice<&mut Int>[t](&mut hits, |h: &mut Int| -> Unit { *h = *h +% 1 });
//>    |           ^^^^^^^^
//>    = its copies would be writers of the same storage
//>
//> error[R-Loan]: `lo` holds the exclusive loan `buf_slice_mut<Int>(&mut v, 0, 3)`, ended by
//>                `buf_slice_mut<Int>(&mut v, 2, 4)`
//>    --> examples/core/bugs.w:127:44
//>     |
//> 127 |             ns.fork(|| -> Unit { fill_view(lo) });
//>     |                                            ^^
//>     = while a borrow is live, nothing else borrows its place `&mut` or writes it
//> note: the loan is taken here
//>    --> examples/core/bugs.w:124:18
//>     |
//> 124 |         let lo = buf_slice_mut<Int>(&mut v, 0, 3);
//>     |                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: and ended here
//>    --> examples/core/bugs.w:125:18
//>     |
//> 125 |         let hi = buf_slice_mut<Int>(&mut v, 2, 4);
//>     |                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Loan]: `hi` holds the exclusive loan `buf_slice_mut<Int>(&mut v, 2, 4)`, ended by handing on
//>                the closure of argument 1, which writes it
//>    --> examples/core/bugs.w:128:44
//>     |
//> 128 |             ns.fork(|| -> Unit { fill_view(hi) })
//>     |                                            ^^
//>     = while a borrow is live, nothing else borrows its place `&mut` or writes it
//> note: the loan is taken here
//>    --> examples/core/bugs.w:125:18
//>     |
//> 125 |         let hi = buf_slice_mut<Int>(&mut v, 2, 4);
//>     |                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: and ended here
//>    --> examples/core/bugs.w:127:13
//>     |
//> 127 |             ns.fork(|| -> Unit { fill_view(lo) });
//>     |             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Spawn]: this uses `hi`, which a cross-thread task writes until its `with` ends: a data race
//>    --> examples/core/bugs.w:128:44
//>     |
//> 128 |             ns.fork(|| -> Unit { fill_view(hi) })
//>     |                                            ^^
//> note: held from here until the `with` that runs it ends
//>    --> examples/core/bugs.w:127:21
//>     |
//> 127 |             ns.fork(|| -> Unit { fill_view(lo) });
//>     |                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Spawn]: this writes, via `hi`, what a cross-thread child captures
//>    --> examples/core/bugs.w:128:44
//>     |
//> 128 |             ns.fork(|| -> Unit { fill_view(hi) })
//>     |                                            ^^
//> note: held from here until the `with` that runs it ends
//>    --> examples/core/bugs.w:127:21
//>     |
//> 127 |             ns.fork(|| -> Unit { fill_view(lo) });
//>     |                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Spawn]: this uses `hi`, which a cross-thread task writes until its `with` ends: a data race
//>    --> examples/core/bugs.w:128:21
//>     |
//> 128 |             ns.fork(|| -> Unit { fill_view(hi) })
//>     |                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: held from here until the `with` that runs it ends
//>    --> examples/core/bugs.w:127:21
//>     |
//> 127 |             ns.fork(|| -> Unit { fill_view(lo) });
//>     |                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
//>
//> error[R-Escape]: `e` depends on the shape of `v` it was borrowed from (its variant or its elements),
//>                  which a write may have changed
//>    --> examples/core/bugs.w:141:10
//>     |
//> 141 |         *e
//>     |          ^
//>
//> error[R-Invariant]: this write may break `Span`'s invariant `lo <= hi`
//>    --> examples/core/bugs.w:149:36
//>     |
//> 149 | fn clobber(s: &mut Span) -> Unit { s.hi = 0 }
//>     |                                    ^^^^^^^^
//>     = the facts here do not entail it
//>
//> error[R-BoundSupply]: `audio_callback` runs within `realtime`, but the `Alloc` capability supplied
//>                       for `a` has clause row {heap, block, halt}
//>    --> examples/core/bugs.w:153:5
//>     |
//> 153 |     audio_callback[a, fr]();
//>     |     ^^^^^^^^^^^^^^^^^^^^^^^
//>     = {heap, block} is not within `realtime`
//>
//> error[R-BoundSupply]: `audio_callback` runs within `realtime`, but the `Free` capability supplied
//>                       for `fr` has clause row {heap, block, halt}
//>    --> examples/core/bugs.w:153:5
//>     |
//> 153 |     audio_callback[a, fr]();
//>     |     ^^^^^^^^^^^^^^^^^^^^^^^
//>     = {heap, block} is not within `realtime`
//>
//> error[W-Move]: use of moved value `k`
//>   --> examples/core/bugs.w:50:72
//>    |
//> 50 | handler Twice[al: Alloc] for Park { once park() cont k { resume k(()); resume k(()) } }
//>    |                                                                        ^^^^^^^^^^^^
//>
//> error[R-Escape]: `c` depends on `self.conn`, which has been moved or destroyed
//>    --> examples/core/bugs.w:106:14
//>     |
//> 106 |     let fd = c.fd;
//>     |              ^
