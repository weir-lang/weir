// corpus.md §5.O.7 R-loan-inst-caps-wrapper ❌ R-HandOut, R-Loan

// R-loan-inst-caps-alias with `U[w, h]` and `w = V[h]` (`shared`): in `U`'s clause the borrow of `a`'s state node is a loan of `w`'s state or of `h`'s, `V`'s `peek` being unknown there, and `b.bump()` enters `h`. The clause check compared only `a`'s own instance with what the use enters (decision 294). The loan is reported at the `with`, where `h` is in `w`'s Δ_inst (`site_loans`, decision 334). Receiver-loan monitor.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
effect X { tail op x() -> Int; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd shared { tail peek() { h.peek() } tail bump() { h.bump() } }
handler U[a: Rd, b: Rd] for X { tail x() { let p = a.peek(); b.bump(); *p } }
fn main() -> Int { with h = H(1) { with w = V[h] { with u = U[w, h] { u.x() } } } }
