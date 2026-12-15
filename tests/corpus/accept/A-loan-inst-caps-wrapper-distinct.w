// corpus.md §5.O.7 A-loan-inst-caps-wrapper-distinct ✅ R-loan-inst-caps-wrapper's neighbour: `U[w, h]` with `w = V[k]` over another instance `k`, so the loan of `a`'s state is of `w`'s or `k`'s, neither of which `b.bump()` enters (decision 294)

// Value 3.
//~ OUTCOME value 3
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
effect X { tail op x() -> Int; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler V[h: Rd](m: Int) for Rd { tail peek() { &self.m } tail bump() { h.bump() } }
handler U[a: Rd, b: Rd] for X { tail x() { let p = a.peek(); b.bump(); *p } }
fn main() -> Int { with h = H(1, 0) { with k = H(2, 0) { with w = V[k](3) { with u = U[w, h] { u.x() } } } } }
