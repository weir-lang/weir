// corpus.md §5.R.6 R-io-reap-sys-not-device ❌ R-Device: `slot_cancel_all` takes the root's `Sys` as well as `Reactor` or `Loopback`, `slot_reap` does not: a blocking call is no device completion a reap could take. Static only
// Decision 2600 (kills `check_slot_op`'s guard `op == SlotOp::CancelAll` replaced with `true`, decision 2561): that mutant gave every device built-in the `Sys` arm, so `slot_reap[sy]` was accepted. The unchecked run never reaps: nothing is in flight.
//~ ERROR R-Device @14
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler Timers[rx: Reactor, sy: Sys](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        loop {
            if slot_inflight(self.s) > 0 {
                let n = slot_reap[sy](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    with ex = Timers[rx, sy](slots[al]()) {
        ()
    };
    1
}
