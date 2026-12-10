// corpus.md §5.L.4 A-op-result-field-loan ✅ R-Loan

// As R-op-result-state-loan with `peek` returning `self.r`: `p` borrows `x`, not the state. `peek` declares `-> &{} Int`, no parameter and not `self`, so its result borrows at most what `h`'s fields borrow (R-HandOut clause 6): `p` borrows `x`, not `h`'s state, so `bump` may enter another clause while it is held.
effect Rd { tail op peek() -> &{} Int; tail op bump() -> Unit; }
handler H(r: &Int, mut n: Int) for Rd { tail peek() { self.r } tail bump() { self.n = self.n +% 1 } }
fn main() -> Int { let x = 5; with h = H(&x, 1) { let p = h.peek(); h.bump(); *p } }
