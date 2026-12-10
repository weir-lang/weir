// corpus.md §5.K.68 A-with-mutual-install-raise-terminal-kernel ✅ R-Bound: `H0`'s `raise` clause installs `H2` and `H2`'s `terminal` clause installs `H0`, each on the `Fatal` it was given: the rounds reach a fixpoint
// A `with`'s effect charged its Δ_inst capabilities' clause rows, which for `d` is the handler's inferred bound: `H0`, checked in round 1 before `H2` required `d: terminates`, published `*`, and the two handlers' clause effects passed it to each other in alternate rounds, so weir reported R-Bound "no fixpoint" where `KW.check` converged. A capability's row is now its installer's to charge, as at a call (found by `model-frag-diff`, decision 787).
//~ OUTCOME value 0
handler H0[d: Fatal] for Throw {
    raise throw(m: Str) { with w = H2[d] { 0 } }
}
handler H2[d: Fatal] for Throw {
    terminal throw(m: Str) { with w = H0[d] { 1 }; d.fatal("t") }
}
fn main[f: Fatal]() -> Int { with h = H0[f] { h.throw("x") } }
