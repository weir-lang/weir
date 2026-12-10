// corpus.md §5.R.6 R-io-submit-aliased-k ❌ R-Device, R-Linear: `slot_submit`'s continuation must be the clause's own `cont k` binder, not a local alias of it

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k {
        let k2 = k;
        slot_submit[rx](self.s, w, k2, op_timeout(ns))
    }
    finally { slot_drop(self.s) }
}
// --- case ---
//~ ERROR R-Linear @11
//~ ERROR R-Device @12
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
