// corpus.md §5.O.4 R-finally-self-borrow-own-op ❌ R-Loan

// In `finally[c] { let p = &mut self.n; c.bump(); *p = 7; () }`, the perform on the own capability enters `bump`, but `point_check` ran only `reentry_check` there, which looks at moved fields, not at borrows of `self` (§8.9). Receiver-loan monitor.
//~ ERROR R-Loan @7
//~ UNCHECKED violation receiver-loan
effect Rd { tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail bump() { self.n = self.n +% 1 } finally[c] { let p = &mut self.n; c.bump(); *p = 7; () } }
fn main() -> Unit { with h = H(1) { h.bump() } }
