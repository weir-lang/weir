// corpus.md §5.R.6 R-io-submit-tail-clause ❌ R-Device: `slot_submit` in a `tail` clause has no `cont k` to submit, so the call is rejected at the call

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    tail op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    tail nap(w: Waker, ns: Int) {
        slot_submit[rx](self.s, w,
            k,
            op_timeout(ns))
    }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Device @11
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
