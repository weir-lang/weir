// corpus.md §5.R.6 R-io-recv-into-int ❌ W-Type: a device buffer is a byte array, so `op_recv` refuses a `&mut Int` operand (decision 389)
// A handler clause still declares the old `&mut Int` buffer form; the device op rejects it at the buffer operand.

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op recv(w: Waker, c: &Fd, b: &mut Int) -> Result<usize, Int>;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once recv(w: Waker, c: &Fd, b: &mut Int) cont k { slot_submit[rx](self.s, w, k, op_recv(c, b, 9223372036854775807)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR W-Type @11
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ()
    }
}
