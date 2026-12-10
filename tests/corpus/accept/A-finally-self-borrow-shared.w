// corpus.md §5.O.4 A-finally-self-borrow-shared ✅ R-Loan (Mode)

// As R-finally-self-borrow-shared with `let p = &self.n` read after `c.bump()`: a `shared` receiver counts only exclusive borrows. Value ().
//~ OUTCOME value ()
effect Rd { tail op bump() -> Unit; }
handler H(mut n: Int) for Rd shared { tail bump() { self.n = self.n +% 1 } finally[c] { let p = &self.n; c.bump(); let v = *p; () } }
fn main() -> Unit { with h = H(1) { h.bump() } }
