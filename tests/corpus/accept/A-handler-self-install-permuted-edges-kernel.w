// corpus.md §5.K.68 A-handler-self-install-permuted-edges-kernel ✅ R-Bound: `H`'s `once` clause installs `H` with its Δ_inst swapped and suspends on `d0`: the clause's S edges to `d0` and `d1` reach a fixpoint
// The published facts' edges are sets (weir's `VecSet`, `no_fixpoint` compares rounds' states): `KW.check` listed the S edges in the order the swap gave, which alternated every round, and reported R-Bound "no fixpoint" at `H` (decision 3573; `model-frag-diff` seed 62902).
//~ OUTCOME value 0
effect E0 { once op o01() -> Unit; }
effect E1 { once op o10(p0: Int) -> Unit; }
handler H[d0: E0, d1: E0] for E1 shared {
    once o10(p0: Int) cont k { with w = H[d1, d0] { 3 }; d0.o01(); resume k(()) }
}
fn main() -> Int {
    0
}
