// corpus.md §5.K.195 R-mut3894-slot-reap-at-index ❌ W-Type: `slot_reap_at`'s index is an `Int` operand, checked like `slot_fail_at`'s: a `Bool` index is refused (decision 3894)
// Kills `check_slot_op`'s arm `SlotOp::ReapAt => &[&int]` deleted, which left the index unchecked and unevaluated by the checker.
//~ ERROR W-Type @19
//~ UNCHECKED ill-formed
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler Timers[lb: Loopback](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let r = slot_reap_at[lb](self.s, true);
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
        ex.nap(ex.waker(), 1)
    };
    1
}
