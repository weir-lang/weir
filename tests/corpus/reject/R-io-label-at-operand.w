// corpus.md §5.R.6 R-io-label-at-operand ❌ W-Type, W-Arity: `slot_label_at[lb](self.s, i, peer)` takes an `Int` index and a `Bool` saying whether the peer's label is asked, all three operands written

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
                let f = slot_label_at[lb](self.s, 0, 1);
                let r = slot_label_at[lb](self.s, 0);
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
