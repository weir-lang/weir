// corpus.md §5.R.6 R-io-field-owned-operand ❌ R-Device, R-Linear, W-Type
// An owned `Fd` handler field is not a `&Fd` operand: `op_accept(self.l)` takes a borrow, and the owned field is neither a borrow parameter nor a shared `&` field (R-Device clause 3, decision 388).

// --- shared setup ---
effect Net {
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    tail op waker() -> Waker;
}
handler Pool[rx: Reactor](s: Slots[Unit, once], l: Fd) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once accept(w: Waker, lx: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(self.l, 9223372036854775807)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Device @11
//~ ERROR R-Linear @11
//~ ERROR W-Type @11
//~ ERROR R-Linear @12
fn main() -> Int {
    0
}
