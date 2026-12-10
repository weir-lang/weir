// corpus.md §5.R.6 R-io-submit-realtime ❌ R-Device: `op_realtime` is never in flight (it reads the wall clock where it is made), so it is not `slot_submit`'s operand, even in a `once` clause whose op answers its `Int`; the unchecked run refuses the submit
//~ UNCHECKED ill-formed

// --- shared setup ---
effect Clk {
    tail op waker() -> Waker;
    once op tick(w: Waker) -> Int;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Clk shared strict cross {
    tail waker() { slot_new(self.s) }
    once tick(w: Waker) cont k { slot_submit[rx](self.s, w, k, op_realtime()) }
    finally {
        loop {
            if slot_inflight(self.s) > 0 { let n = slot_reap[rx](self.s); () } else { break }
        };
        slot_drop(self.s)
    }
}
// --- case ---
//~ ERROR R-Device @11
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        let t = ex.tick(ex.waker());
        ()
    }
}
