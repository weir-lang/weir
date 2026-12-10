// corpus.md §5.P R-bound-handler-declared-supply ❌ R-Bound, R-UnusedCap

// A-bound-on-handler's `H` supplied a `raise` `Catch`: the declared bound holds although no clause needs it. As A-bound-on-handler, supplied a `raise` `Throw`: the declared bound is honoured even though no clause needs it.
//~ ERROR R-Bound @10
//~ ERROR R-UnusedCap @8
effect E { tail op x() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler H[t: Throw { throw: terminal }] for E { tail x() { event("x") } }
fn main() -> Unit {
    with t = Catch { with h = H[t] { h.x() } }
}
