// corpus.md §5.R.6 R-io-op-arity ❌ W-Arity, R-Linear: `op_timeout` takes one argument, and a `slot_submit` operand with two is rejected; the unchecked run halts ill-formed at the submit

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns, 1)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Linear @10
//~ ERROR W-Arity @10
//~ UNCHECKED ill-formed
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
