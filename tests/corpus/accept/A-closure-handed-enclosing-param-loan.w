// corpus.md §5.K.64 A-closure-handed-enclosing-param-loan ✅ R-Loan: a closure with no capability parameters, handed on, borrows one enclosing capability parameter's state and enters another
// The loan is on `k`'s parameters, not the closure's: `k`'s summary carries it to `k[g, h]`, where `g = G[h2]` does not reach `h`, and handing the closure on is not R-Loan (decision 735's `param_loans` keeps only loans on the closure's own parameters). Value 1. (kills `replace < with <= in ClosureSig::param_loans` on the capability pairs)
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn run(f: fn() -> Int) -> Int { f() }
fn k[c: X, e: Rd]() -> Int { run(|| -> Int { let p = e.peek(); c.x(); *p }) }
fn main() -> Int {
    with h = H(1, 0) { with h2 = H(5, 0) { with g = G[h2] { k[g, h]() } } }
}
