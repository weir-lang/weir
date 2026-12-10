// corpus.md §5.R.6 R-io-submit-in-finally ❌ R-Device: `slot_submit` is written in the handler's `finally`, which runs the drain and has no `cont k` to submit

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        let w = slot_new(self.s);
        slot_submit[rx](self.s,
            w,
            k,
            op_timeout(1));
        slot_drop(self.s)
    }
}
// --- case ---
//~ ERROR R-Device @13
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
