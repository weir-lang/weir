// corpus.md §5.K.182 R-held-inside-borrow-param-write ❌ R-Spawn, R-Loan: `start[ex](&b)` lends `b` to a task that reads it until the `Pool`'s `finally`; the body suspends, then writes `b`; unchecked, the write races the task's read
// Decision 1823: the call holds the argument for `l` as `start`'s bound `inside(l)` says, until the `with` ends (a `<held task>` of its scope), so the write meets its loan (R-Loan) and runs beside the task (R-Spawn clause 14).
//~ ERROR R-Loan @53
//~ ERROR R-Spawn @53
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
pub fn start[ex: Exec migrates cross inside(l)](l: &B) -> Unit {
    ex.spawn(|| -> Unit { let v = l.v; event("read") })
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let b = B { v: 5 };
    with ex = Pool[rx, th](slots[al]()) { start[ex](&b); ex.readable(1); b.v = 7; event("wrote") };
    b.v
}
//| with Seq(slots()) { start(&b); b.v = 7 };
