// corpus.md §5.O.7 A-loan-inst-shared-wrapper-shared ✅ R-loan-inst-shared-wrapper-params' neighbour: `V[s]` over the `shared` `S`, so every instance `f`'s loan of `a`'s state may borrow is `shared`, and the shared borrow `p` conflicts with neither (decision 294)

// Value 2. `S` lends `self.k`, a field it does not declare `mut`, and writes `n`: it lent its `mut` `n`, a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062).
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd shared { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd shared { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd, b: Rd]() -> Int { let p = a.peek(); b.bump(); *p }
fn main() -> Int { with s = S(2, 1) { with w = V[s] { f[w, s]() } } }
