// corpus.md §5.L.4 R-op-result-state-loan ❌ R-HandOut, R-Loan

// `p` borrows `h`'s state and is read after `bump` entered another clause of the exclusive instance (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p } }
//| with h = H(1) { let p = h.peek(); h.bump(); *p }
