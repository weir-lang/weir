// corpus.md §5.O.4 R-loan-state-via-inst-closure ❌ R-HandOut, R-Loan

// As R-loan-state-via-inst, with `let f = || -> Unit { g.x() }; f()`: a closure call enters what the closure's body enters. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int { with h = H(1) { with g = G[h] { let p = h.peek(); let f = || -> Unit { g.x() }; f(); *p } } }
