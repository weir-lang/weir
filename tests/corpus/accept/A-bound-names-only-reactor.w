// corpus.md §5.J A-bound-names-only-reactor ✅ a function within `names only {Alloc, Reactor}` makes a handler that submits on its `Reactor`
// `names only {Alloc, Reactor}` holds `Reactor`'s one op (decision 5760), so the declared `rx: Reactor` and `slot_submit` in `H`'s clause are admitted, in the checker and in `effect-row`. Nothing reaps the entry, so `finally` drops a table that still holds its continuation and the run halts, as in A-io-submit-local-like-op.
//~ OUTCOME halt "`slot_drop` of a table holding continuations"
// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally { slot_drop(self.s) }
}
// --- case ---
limit soft = names only {Alloc, Reactor};
fn f[rx: Reactor, al: Alloc]() -> Unit within soft { with ex = H[rx](slots[al]()) { ex.nap(ex.waker(), 1) } }
fn main[rx: Reactor, al: Alloc]() -> Unit { f[rx, al]() }
//| fn f() within soft with Reactor, Alloc { with ex = H(slots()) { ex.nap(ex.waker(), 1) } }
