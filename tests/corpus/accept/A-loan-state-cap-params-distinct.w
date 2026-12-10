// corpus.md §5.O.4 A-loan-state-cap-params-distinct ✅ R-Loan

// As R-loan-state-cap-params, called as `f[g, h]()` with `g = G[k]`: the instance supplied for `c` does not reach `h`. Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn main() -> Int { with h = H(1) { with k = H(2) { with g = G[k] { f[g, h]() } } } }
