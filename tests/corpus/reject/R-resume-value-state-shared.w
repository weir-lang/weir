// corpus.md §5.O.2 R-resume-value-state-shared ❌ R-HandOut, R-Loan, R-SharedState

// As R-resume-value-state-loan under a `shared` receiver, with `resume k(&mut self.n)` and `*p = 3` after `h.bump()` (§8.9). Receiver-loan monitor. As R-resume-value-state-loan under a `shared` receiver, with an exclusive borrow `&mut self.n` (R-Loan, Mode).
//~ ERROR R-HandOut @10
//~ ERROR R-SharedState @10
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { once op peek() -> &mut Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd shared {
    once peek() cont k { resume k(&mut self.n) }
    tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p = 3; *p } }
