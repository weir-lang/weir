// corpus.md §5.R.6 R-io-field-mut-operand ❌ R-Device, W-Type
// A `&mut Slice u8` handler field is not a read-only operand: `op_recv(c, self.b)` writes through it, and its origins are what the fields borrow, not the perform site's frame, so the device's write into `self.b` is rejected (R-Device clause 3, decision 388).

// --- shared setup ---
effect Net {
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    tail op waker() -> Waker;
}
handler Pool[rx: Reactor](s: Slots[Unit, once], b: &mut Slice u8) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_recv(c, self.b, 9223372036854775807)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Device @13
//~ ERROR W-Type @13
fn main[rx: Reactor, al: Alloc]() -> Int {
    let n = array_repeat(0u8, 4);
    with ex = Pool[rx](slots[al](), array_view_mut(&mut n)) { () };
    0
}
