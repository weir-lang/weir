// corpus.md §5.R.6 R-io-fail-at-reactor ❌ R-Device: `slot_fail_at` and `slot_short_at` take the root's `Loopback`, whose network's faults and counts are the program's; on the process's device (`Reactor`) they are the kernel's, so neither takes its capability

//~ ERROR R-Device @15
//~ ERROR R-Device @16
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler Timers[rx: Reactor](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        loop {
            if slot_inflight(self.s) > 0 {
                let f = slot_fail_at[rx](self.s, 0, 104);
                let r = slot_short_at[rx](self.s, 0, 7);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    with ex = Timers[rx](slots[al]()) {
        ()
    };
    1
}
