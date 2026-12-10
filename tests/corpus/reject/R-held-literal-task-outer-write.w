// corpus.md §5.K.193 R-held-literal-task-outer-write ❌ R-Spawn: a task spawned through `ex`, whose literal spawns an inner task through the outer `with`'s `outer` reading `b` (plus `a` and `c` on the right of the later write): `main` holds the inner task from the literal on, a cross-thread child of `outer`'s `with` scope, so the body's write of `b` after `outer.readable` races its read; unchecked, a data race
// Decision 1921 (decision 1900's `hold_literal_tasks`, `HeldOut::renamed`'s `deps`): the literal's held task, renamed out of its body, is a child of the scope binding `outer`.
//~ ERROR R-Spawn @57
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
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let a = B { v: 1 };
    let c = B { v: 2 };
    let b = B { v: 5 };
    with outer = Pool[rx, th](slots[al]()) {
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit { outer.spawn(|| -> Unit { let v = b.v; event("read") }) });
            ()
        };
        outer.readable(1);
        b.v = a.v +% c.v;
        event("wrote")
    };
    b.v
}
