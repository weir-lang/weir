// corpus.md §5.O.4 R-finally-self-borrow-shared ❌ R-Loan

// As R-finally-self-borrow-own-op under a `shared` receiver: `p = &mut self.n` is an exclusive borrow. Receiver-loan monitor.
//~ ERROR R-Loan @7
//~ UNCHECKED violation receiver-loan
effect Rd { tail op bump() -> Unit; }
handler H(mut n: Int) for Rd shared { tail bump() { self.n = self.n +% 1 } finally[c] { let p = &mut self.n; c.bump(); *p = 7; () } }
fn main() -> Unit { with h = H(1) { h.bump() } }
