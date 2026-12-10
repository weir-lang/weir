// corpus.md §5.K.68 A-handler-self-install-permuted-kernel ✅ R-Bound: `H` installs itself in its own clause with its Δ_inst swapped: inference reaches a fixpoint
// The published facts name instances as sets: `KW.check` listed them in the order the swap gave, which alternated every round, and reported R-Bound for a fixpoint it never saw (`Eff.canon`, decision 746).
//~ OUTCOME value 0
effect E { tail op go() -> Int; raise op stop() -> !; }
handler H[a: Fatal, b: Fatal] for E {
    tail go() { with w = H[b, a] { 0 } }
    terminal stop() { b.fatal("t") }
}
fn main[f: Fatal]() -> Int { with h = H[f, f] { h.go() } }
