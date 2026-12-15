// corpus.md §5.O.4 R-loan-state-via-inst ❌ R-HandOut, R-Loan

// `state_loan` compared live loans with the state of the capability named at the use only, not with every instance the use `enters` (its Δ_inst reach): `g.x()` enters `h` through `G`'s clause while `p` borrows `h`'s state (§8.9). Receiver-loan monitor. Variants: `g` passed to a helper that performs on it (R-loan-state-via-inst-helper), and a closure over `g` called (R-loan-state-via-inst-closure).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int { with h = H(1) { with g = G[h] { let p = h.peek(); g.x(); *p } } }
//| effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
//| handler H(n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n + 1 } }
//| effect X { tail op x() -> Unit; }
//| handler G[e: Rd] for X { tail x() { e.bump() } }
//| fn main() -> Int { with h = H(1) { with g = G[h] { let p = h.peek(); g.x(); *p } } }
