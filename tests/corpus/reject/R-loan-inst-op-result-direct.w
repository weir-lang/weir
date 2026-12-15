// corpus.md §5.O.7 R-loan-inst-op-result-direct ❌ R-HandOut, R-Loan

// As R-loan-inst-op-result with `h.bump()`. Receiver-loan monitor. As R-loan-inst-op-result, entering `h` directly.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn main() -> Int { with h = H(1) { with w = V[h] { let p = w.peek(); h.bump(); *p } } }
