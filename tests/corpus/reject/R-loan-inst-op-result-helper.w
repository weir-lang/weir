// corpus.md §5.O.7 R-loan-inst-op-result-helper ❌ R-HandOut, R-Loan

// As R-loan-inst-op-result-direct with `let p = pk[w]()`, `fn pk[a: Rd]() -> &Int { a.peek() }`: a helper's op result of a capability argument (`InstSummary::borrows_caps`) depends on the states of its Δ_inst too. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn pk[a: Rd]() -> &Int { a.peek() }
fn main() -> Int { with h = H(1) { with w = V[h] { let p = pk[w](); h.bump(); *p } } }
