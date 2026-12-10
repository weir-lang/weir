// corpus.md §5.O.4 R-finally-self-borrow-helper ❌ R-Loan

// As R-finally-self-borrow-own-op, with `kick[c]()` for `fn kick[c: Rd]() -> Unit { c.bump() }`. Receiver-loan monitor.
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Rd { tail op bump() -> Unit; }
fn kick[c: Rd]() -> Unit { c.bump() }
handler H(mut n: Int) for Rd { tail bump() { self.n = self.n +% 1 } finally[c] { let p = &mut self.n; kick[c](); *p = 7; () } }
fn main() -> Unit { with h = H(1) { h.bump() } }
