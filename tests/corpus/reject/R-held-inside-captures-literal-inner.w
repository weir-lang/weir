// corpus.md §5.K.182 R-held-inside-captures-literal-inner ❌ R-Bound, R-Escape: `g`, a literal written inside the `with`s it is called in, captures `b`, bound inside them, and its bound says `ex` is inside `captures`; unchecked, the task reads `b` after its scope ended
// Decision 1824: `inside(captures)` at a call of a closure local compares the levels of what its literal captures with the `with`'s. Decision 2661: the task the body hands over at the call is held by `ex`'s `with`, not by `g`'s capability parameter, so it holds `b` past the block that binds it (R-Escape).
//~ ERROR R-Escape @51
//~ ERROR R-Bound @53
//~ UNCHECKED violation cont-capture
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
fn main[rx: Reactor, al: Alloc]() -> Int {
    with c = Ticker {
        with ex = Seq[rx](slots[al]()) {
            let b = B { v: 7 };
            let g = fn[ex: Exec any cross inside(c, captures), c: Clk any portable] || -> Unit {
                ex.spawn(|| -> Unit { let v = b.v; c.tick() })
            };
            g[ex, c]()
        }
    };
    0
}
//| with Ticker { with Seq(slots()) { let b = B { v: 7 }; let g = || with Exec any cross inside(Clk, captures), Clk any portable { spawn(|| { let v = b.v; tick() }) }; g() } };
