// corpus.md §5.O.4 R-loan-state-via-inst-helper ❌ R-HandOut, R-Loan

// As R-loan-state-via-inst, with `fn go[c: X]() -> Unit { c.x() }` called as `go[g]()`: a call's capability list enters each capability and its Δ_inst. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn go[c: X]() -> Unit { c.x() }
fn main() -> Int { with h = H(1) { with g = G[h] { let p = h.peek(); go[g](); *p } } }
