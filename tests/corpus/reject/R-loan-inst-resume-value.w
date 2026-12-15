// corpus.md §5.O.7 R-loan-inst-resume-value ❌ R-HandOut, R-Loan

// `handler V[h: Rd] for Pk { once peek() cont k { resume k(h.peek()) } }`: the `resume` value is the op result, and it borrows `H`'s state (`Handed::own`). Receiver-loan monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
effect Pk { once op peek() -> &Int; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Pk { once peek() cont k { resume k(h.peek()) } }
fn main() -> Int { with h = H(1) { with w = V[h] { let p = w.peek(); h.bump(); *p } } }
