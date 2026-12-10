// corpus.md §5.J R-bound-names-only-reactor-handler-supply ❌ R-BoundSupply: a function within `names only {Signal, Alloc, Net3}` is handed a `Net3` handler whose `once` clause submits on the root `Reactor`
// `Reactor` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760): the clause row of the `H` supplied for `ex` names `Reactor`, which the limit does not hold (R-BoundSupply). No `effect-row` witness: `nap`'s clause runs once its suspension has captured `f`'s frame, outside the extent, as under the alias system (whose R-AliasSupply rejected it the same way).
//~ ERROR R-BoundSupply @17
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
limit soft = names only {Signal, Alloc, Net3};
fn f[ex: Net3]() -> Unit within soft { ex.nap(ex.waker(), 1) }
fn main[rx: Reactor, al: Alloc]() -> Unit { with ex = H[rx](slots[al]()) { f[ex]() } }
//| fn f() within soft with ex: Net3 { ex.nap(ex.waker(), 1) }
