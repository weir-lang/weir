// corpus.md §5.K.193 R-held-inside-captures-not-in-unit ❌ R-Bound: `relay` calls its literal `g`, whose callback bound says `ex` is inside `captures`, with its own `ex` parameter: that `with` is not in `relay` and may outlive what the literal captures, though this one captures nothing
// Decision 1921 (decision 1824's `Supplied::outside`): `inside(captures)` is met only where the `with` is in the calling unit (R-Bound clause 21).
//~ ERROR R-Bound @46
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Seq[rx: Reactor](s: Slots[Unit, once]) for Exec shared cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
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
fn relay[ex: Exec any cross]() -> Unit {
    let g = fn[ex: Exec any cross inside(captures)] || -> Unit { ex.spawn(|| -> Unit { event("task") }) };
    g[ex]()
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    with ex = Seq[rx](slots[al]()) { relay[ex]() };
    0
}
