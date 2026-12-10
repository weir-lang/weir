// corpus.md §5.K.182 A-held-inside-cap ✅ R-Held: a task `go` spawns through its `Pool` performs on `go`'s `Clk` parameter, whose `with` the bound `inside(c)` says encloses the `Pool`'s
// Decision 1820: a held task may capture a capability its executor is bound inside; `main` installs `Ticker` outside `Pool`.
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
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with c = Ticker { with ex = Pool[rx, th](slots[al]()) { go[ex, c]() } };
    0
}
