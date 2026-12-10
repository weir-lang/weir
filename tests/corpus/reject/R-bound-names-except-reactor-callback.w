// corpus.md §5.J R-bound-names-except-reactor-callback ❌ R-Residual: a function within `names except {Reactor}` runs a callback whose handler submits on the root `Reactor`
// `Reactor` declares no op and includes none, so it is one op of its own, the capability itself (decision 5760), which `names except {Reactor}` excludes; the callback's residual names it at `slot_submit` (R-Residual clause 2). Unchecked, `effect-row` charges `Reactor` there.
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
limit soft = names except {Reactor};
fn f(cb: fn() -> Unit) -> Unit within soft { cb() }
fn main[rx: Reactor, al: Alloc]() -> Unit { f(|| -> Unit { with ex = H[rx](slots[al]()) { ex.nap(ex.waker(), 1) } }) }
//| fn f(cb: fn()) within soft { cb() }
