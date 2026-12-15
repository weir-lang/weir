// corpus.md §5.O.4 R-loan-closure-cap-params-handed ❌ R-HandOut, R-Loan: a closure with capability parameters that borrows one's state and enters the other is handed on as a callback
// The callee calls `f[g, h]()` with `g = G[h]`; it sees only the callback's type, and the caller passing the closure cannot see what the callee supplies, so the loan is checkable only at a call by name: handing such a closure on is R-Loan, as handing on a summarised one is W-ClosureBorrow (decision 735). Before, accepted, and the receiver-loan monitor fired.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @14
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn run(f: fn[c: X any, e: Rd any]() -> Int) -> Int {
    with h = H(1) { with g = G[h] { f[g, h]() } }
}
fn main() -> Int {
    run(fn[c: X any, e: Rd any] || -> Int { let p = e.peek(); c.x(); *p })
}
