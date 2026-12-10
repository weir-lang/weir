// corpus.md §5.R.6 R-io-submit-not-cross ❌ R-Device, R-Linear: `slot_submit` is written in a handler that is not `cross`, so its clause cannot suspend the submitter

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Device @10
//~ ERROR R-Linear @10
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
