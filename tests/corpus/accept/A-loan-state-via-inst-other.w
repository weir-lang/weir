// corpus.md §5.O.4 A-loan-state-via-inst-other ✅ R-Loan

// As R-loan-state-via-inst, with `g = G[k]` for another instance `k` of `H`: `g.x()` enters `k`, not `h`. Value 1. As R-loan-state-via-inst, but `g`'s Δ_inst holds another instance `k`, not `h`.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int { with h = H(1) { with k = H(2) { with g = G[k] { let p = h.peek(); g.x(); *p } } } }
