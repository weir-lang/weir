// corpus.md §5.R.6 R-io-op-type-args ❌ W-Arity: a device op takes no type arguments, so `op_timeout<Int>` as `slot_submit`'s operand is rejected even with no capabilities

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout<Int>(ns)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR W-Arity @10
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
