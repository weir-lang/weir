// corpus.md §5.S R-loan-inst-across-cancel ❌ R-HandOut, R-Bound

// As R-loan-inst-across-resume with `cancel k`: the cancelled body's `on_abort` guard performs `e.bump()` while the clause holds `p` (decision 146). Unchecked, receiver-loan monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Bound @11
//~ UNCHECKED violation receiver-loan
effect P { once op park() -> Int; }
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler E(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler H[e: Rd] for P { once park() cont k { let p = e.peek(); cancel k; *p } }
fn main() -> Int { with e = E(1) { with h = H[e] { let x = h.park() on_abort { e.bump() }; x } } }
