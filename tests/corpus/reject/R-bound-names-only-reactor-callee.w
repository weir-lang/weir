// corpus.md §5.J R-bound-names-only-reactor-callee ❌ R-Residual: a function within `names only {Signal, Alloc}` hands its `Reactor` to an unlimited callee whose handler submits on it
// `Reactor` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names only {Signal, Alloc}` does not hold, so `f`'s declared `rx: Reactor` is outside the limit. Unchecked, `effect-row` charges `Reactor` at `slot_submit` in `H`'s clause, inside `f`'s extent: the instance is made inside it, but the root `Reactor` it submits on is not.
//~ ERROR R-Residual @18
//~ UNCHECKED violation effect-row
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
limit soft = names only {Signal, Alloc};
fn g[rx: Reactor, al: Alloc]() -> Unit { with ex = H[rx](slots[al]()) { ex.nap(ex.waker(), 1) } }
fn f[rx: Reactor, al: Alloc]() -> Unit within soft { g[rx, al]() }
fn main[rx: Reactor, al: Alloc]() -> Unit { f[rx, al]() }
//| fn f() within soft with Reactor, Alloc { g() }
