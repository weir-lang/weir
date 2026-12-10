// corpus.md §5.K.182 A-held-inside-passed-on ✅ R-Bound: `relay` hands its own `ex` and `c` to `go`, whose bound says `ex` is inside `c`: `relay`'s own bound says so, inferred from that call
// Decision 1820: a capability parameter meets `inside(x)` through its own bound; the private `relay` infers it from `go`'s.
//~ OUTCOME value 0
//~ TRACE tick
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
pub fn go[ex: Exec migrates cross inside(c), c: Clk portable]() -> Unit {
    ex.spawn(|| -> Unit { c.tick() })
}
fn relay[ex: Exec migrates cross, c: Clk portable]() -> Unit { go[ex, c]() }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with c = Ticker { with ex = Pool[rx, th](slots[al]()) { relay[ex, c]() } };
    0
}
