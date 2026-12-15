// corpus.md §5.O.4 A-closure-cap-params-unrelated ✅ R-Loan: a closure that borrows one capability parameter's state and enters the other, called with unrelated instances
// R-loan-closure-cap-params-call's neighbour: `g = G[h2]` does not reach `h`, so the loan the closure reports on its parameters meets nothing at `f[g, h]()` (decision 735). Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int {
    let f = fn[c: X any, e: Rd any] || -> Int { let p = e.peek(); c.x(); *p };
    with h = H(1, 0) { with h2 = H(5, 0) { with g = G[h2] { f[g, h]() } } }
}
