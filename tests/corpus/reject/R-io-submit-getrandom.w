// corpus.md §5.R.6 R-io-submit-getrandom ❌ R-Device: `op_getrandom` is never in flight (it fills its buffer where it is made), so it is not `slot_submit`'s operand, even in a `once` clause whose op answers its `Unit` and whose buffer is the perform site's; the unchecked run refuses the submit
//~ UNCHECKED ill-formed

// --- shared setup ---
effect Seed {
    tail op waker() -> Waker;
    once op fill(w: Waker, b: &mut Slice u8) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Seed shared strict cross {
    tail waker() { slot_new(self.s) }
    once fill(w: Waker, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_getrandom(b)) }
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
        let b: Array[8] u8 = array_repeat(0u8, 8);
        ex.fill(ex.waker(), array_view_mut(&mut b))
    }
}
