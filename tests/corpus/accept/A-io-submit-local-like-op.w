// corpus.md §5.R.6 A-io-submit-local-like-op ✅ A local closure named `op_timeout` beside `slot_submit`'s last operand `op_timeout(ns)`: a call of a built-in's name is the built-in whatever binder is in scope, so the operand is the device op (decision 3913; R-Device and R-Linear before, when the local shadowed it in the checker alone). Nothing reaps the entry, so `finally` drops a table that still holds its continuation and the run halts
//~ OUTCOME halt "`slot_drop` of a table holding continuations"
// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k {
        let op_timeout = |t: Int| -> Int { t };
        slot_submit[rx](self.s, w, k, op_timeout(ns))
    }
    finally { slot_drop(self.s) }
}
// --- case ---
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = H[rx](slots[al]()) {
        ex.nap(ex.waker(), 1)
    }
}
