// corpus.md §5.K.193 R-held-nested-closure-write-read ❌ R-Spawn: a task through a `cross` `Pool` hands `apply` a closure writing `c`; the body suspends, then reads `c`: the task's literal writes what its inner closure writes; unchecked, a data race
// Decision 1921 (`check_expr_kind`'s closure `cap_writes`): what an inner literal writes of the enclosing literal's captures, the enclosing literal writes when the inner one is called.
//~ ERROR R-Spawn @52
//~ UNCHECKED violation data-race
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
effect Clk { tail op tick() -> Unit; }
handler Ticker for Clk shared { tail tick() { event("tick") } }
struct B: forget { v: Int }
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let c = B { v: 0 };
    let d = B { v: 0 };
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { apply(|| -> Unit { c.v = 1 }); event("wrote") });
        ex.readable(1);
        d.v = c.v;
        event("read")
    };
    d.v
}
