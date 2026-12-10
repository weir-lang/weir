// corpus.md §5.R.6 R-io-label-at-reactor ❌ R-Device: `slot_label_at` takes the root's `Loopback`, as `slot_bytes_at` does: it names an entry as `slot_enabled` counts them, and on the process's device (`Reactor`) the order is the kernel's, so it does not take its capability

//~ ERROR R-Device @14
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
                let f = slot_label_at[rx](self.s, 0, false);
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
