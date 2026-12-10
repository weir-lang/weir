// corpus.md §5.K.182 A-held-inside-borrow-param ✅ R-Held: a task `start` spawns reads its borrow parameter's referent, which its bound `inside(l)` says outlives the executor's `with`; the caller lends `b`, bound before that `with`
// Decision 1820: R-Held clause 5 admits a dependence on what the capability's bound has its `with` inside; R-Bound checks the nesting at `start[ex](&b)`.
//~ OUTCOME value 5
//~ TRACE read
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
pub fn start[ex: Exec migrates cross inside(l)](l: &B) -> Unit {
    ex.spawn(|| -> Unit { let v = l.v; event("read") })
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let b = B { v: 5 };
    with ex = Pool[rx, th](slots[al]()) { start[ex](&b) };
    b.v
}
//| pub fn start(l: &B) with Exec cross inside(l) { spawn(|| { let v = l.v; event("read") }) }
