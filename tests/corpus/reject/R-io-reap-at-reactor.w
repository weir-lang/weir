// corpus.md §5.R.6 R-io-reap-at-reactor ❌ R-Device: `slot_reap_at` and `slot_enabled` take the root's `Loopback`, the simulated network whose order is the program's; on the process's device (`Reactor`) the order is the kernel's, so neither takes its capability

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
                let n = slot_enabled[rx](self.s);
                let r = slot_reap_at[rx](self.s, 0);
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
