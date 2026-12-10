// corpus.md §5.K.193 R-held-literal-task-outer-mut-read ❌ R-Spawn: R-held-literal-task-outer-write with the inner task writing `b` through a captured `&mut` and the body reading `b`; unchecked, a data race
// Decision 1921 (decision 1900's `hold_task`, `hold_literal_tasks`, `HeldOut::renamed`'s `copies`): the literal's task holds its copy of `r`, a `<task copy>` of `outer`'s scope whose writes `child_writes` reaches.
//~ ERROR R-Spawn @58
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
    let b = B { v: 5 };
    let c = B { v: 0 };
    with outer = Pool[rx, th](slots[al]()) {
        let r = &mut b;
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit { outer.spawn(|| -> Unit { r.v = 9; event("wrote") }) });
            ()
        };
        outer.readable(1);
        c.v = b.v +% a.v;
        event("read")
    };
    c.v
}
