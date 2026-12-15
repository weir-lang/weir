// corpus.md §5.O.2 R-resume-value-state-loan ❌ R-Loan

// As R-resume-value-state-escape inside the `with`: the result is a loan of the state (decision 70), live across `h.bump()` (§8.9). Receiver-loan monitor. `p` borrows the state through `peek`'s `resume` value, of a field not declared `mut` (R-HandOut clause 8 admits it), and is live across `h.bump()` (R-Loan).
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Rd { once op peek() -> &Bool; tail op bump() -> Unit; }
handler H(k: Bool, mut n: Int) for Rd { once peek() cont c { resume c(&self.k) } tail bump() { self.n = self.n +% 1 } }
fn main() -> Int { with h = H(true, 1) { let p = h.peek(); h.bump(); if *p { 1 } else { 0 } } }
//| effect Rd { once fn peek() -> &Bool; fn bump(); }
//| handler H(k: Bool, mut n: Int) for Rd { once fn peek() cont c { resume c(&self.k) } fn bump() { self.n += 1 } }
//| fn main() -> Int { with h = H(true, 1) { let p = h.peek(); h.bump(); if *p { 1 } else { 0 } } }
