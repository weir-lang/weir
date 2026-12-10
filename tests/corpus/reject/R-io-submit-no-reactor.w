// corpus.md §5.R.6 R-io-submit-no-reactor ❌ W-Arity, R-Linear: `slot_submit` takes one `Reactor` capability, and a call with none is rejected

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H(s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit(self.s, w, k, op_timeout(ns)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Linear @10
//~ ERROR W-Arity @10
fn main[al: Alloc]() -> Unit {
    with ex = H(slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
