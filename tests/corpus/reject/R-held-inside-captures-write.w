// corpus.md §5.K.182 R-held-inside-captures-write ❌ R-Spawn: a literal whose bound says `ex` is inside `captures` spawns a task reading its capture `b`, suspends, then writes `b`; unchecked, the write races the task's read
// Decision 1823: a task through a capability whose `with` is not in this code is held until this code ends, so what runs beside it is compared.
//~ ERROR R-Spawn @55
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
fn run[rx: Reactor, th: Threads, al: Alloc](body: fn[ex: Exec migrates cross portable inside(c, captures), c: Clk any portable]() -> Unit) -> Unit {
    with c = Ticker { with ex = Pool[rx, th](slots[al]()) { body[ex, c]() } }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let b = B { v: 7 };
    run[rx, th, al](fn[ex: Exec migrates cross portable inside(c, captures), c: Clk any portable] || -> Unit {
        ex.spawn(|| -> Unit { let v = b.v; event("read") });
        ex.readable(1);
        b.v = 9;
        event("wrote")
    });
    b.v
}
