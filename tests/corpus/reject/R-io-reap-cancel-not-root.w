// corpus.md §5.K.192 R-io-reap-cancel-not-root ❌ R-Device, W-Arity: `slot_reap` and `slot_cancel` take the root's `Reactor` or `Loopback`; a `Threads` capability, or none, is no device
// Decision 1920's survivor: deleting `CapArity::Device`'s arm in `check_slot_op` left the device built-ins (`slot_reap`, `slot_cancel`, `slot_cancel_all`) with no root capability check, so both calls were accepted.
//~ ERROR W-Arity @13
//~ ERROR R-Device @17
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op stop(w: Waker) -> Unit;
}
handler Timers[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    tail stop(w: Waker) { slot_cancel(self.s, w) }
    finally {
        loop {
            if slot_inflight(self.s) > 0 {
                let n = slot_reap[th](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Timers[rx, th](slots[al]()) {
        ()
    };
    1
}
