// corpus.md §5.O.7 R-loan-inst-op-result-params ❌ R-HandOut, R-Loan

// `fn f[a: Rd, b: Rd]() -> Int { let p = a.peek(); b.bump(); *p }` called as `f[w, h]()`: a loan of a capability parameter's state may be of a state in its Δ_inst, so the caller's pair check (`summary_loans`, and `callback_loans`) compares the entered instance with the lent one and everything it reaches (`lent`). Receiver-loan monitor. `f` lends `a`'s state across `b.bump()`; `main` supplies `w` and the `h` in its Δ_inst.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd, b: Rd]() -> Int { let p = a.peek(); b.bump(); *p }
fn main() -> Int { with h = H(1) { with w = V[h] { f[w, h]() } } }
