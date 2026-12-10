// corpus.md §5.R.6 R-io-fail-at-operand ❌ W-Type, W-Arity: `slot_fail_at[lb](self.s, i, e)` and `slot_short_at[lb](self.s, i, r)` take an `Int` index and an `Int` errno or draw, all three operands written

//~ ERROR W-Type @15
//~ ERROR W-Arity @16
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler Timers[lb: Loopback](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    finally {
        loop {
            if slot_inflight(self.s) > 0 {
                let f = slot_fail_at[lb](self.s, 0, true);
                let r = slot_short_at[lb](self.s, 0);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[lb: Loopback, al: Alloc]() -> Int {
    with ex = Timers[lb](slots[al]()) {
        ()
    };
    1
}
