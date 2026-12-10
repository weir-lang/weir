// corpus.md §5.O.4 A-finally-self-borrow-after-op ✅ R-Loan

// As R-finally-self-borrow-own-op with the borrow taken after `c.bump()`. Value ().
//~ OUTCOME value ()
effect Rd { tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail bump() { self.n = self.n +% 1 } finally[c] { c.bump(); let p = &mut self.n; *p = 7; () } }
fn main() -> Unit { with h = H(1) { h.bump() } }
