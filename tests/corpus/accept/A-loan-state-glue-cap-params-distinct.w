// corpus.md §5.O.4 A-loan-state-glue-cap-params-distinct ✅ R-Loan

// As R-loan-state-glue-cap-params with `g = G[k]`, which does not reach `h`. Value 0. As R-loan-state-glue-cap-params, but `destroy[g, h] d` supplies `c = G[k]`, which does not reach `h`.
//~ OUTCOME value 0
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
struct D: destruct { v: Int } drop[c: X, e: Rd] { let p = e.peek(); c.x(); let y = *p; () }
fn main() -> Int { with h = H(1, 0) { with k = H(2, 0) { with g = G[k] { let d = D { v: 1 }; destroy[g, h] d; 0 } } } }
