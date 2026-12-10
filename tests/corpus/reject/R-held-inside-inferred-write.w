// corpus.md §5.K.182 R-held-inside-inferred-write ❌ R-Spawn, R-Loan: R-held-inside-borrow-param-write with `start` private: its inferred `inside(l)` holds the loan at the call as a declared one does
// Decision 1823: the record is a fact of the callee's summary, its bound, inferred or declared.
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
fn start[ex: Exec](l: &B) -> Unit {
    ex.spawn(|| -> Unit { let v = l.v; event("read") })
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let b = B { v: 5 };
    with ex = Pool[rx, th](slots[al]()) { start[ex](&b); ex.readable(1); b.v = 7; event("wrote") };
    b.v
}
