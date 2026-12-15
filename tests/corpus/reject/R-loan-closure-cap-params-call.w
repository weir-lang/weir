// corpus.md §5.O.4 R-loan-closure-cap-params-call ❌ R-HandOut, R-Loan: a closure with capability parameters borrows one's state and enters the other; its call by name supplies `g = G[h]` and `h`
// R-loan-state-cap-params for a closure called by name: `f[g, h]()` supplies instances one of which is in the other's Δ_inst. A closure's summary named its own capability parameters by uid and no call instantiated its loans on them, so the call was accepted and the receiver-loan monitor fired (decision 735). Now the call checks them against what it supplies, as a callee's summary's are (`ClosureSig::param_loans`, `summary_loans`).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn main() -> Int {
    let f = fn[c: X any, e: Rd any] || -> Int { let p = e.peek(); c.x(); *p };
    with h = H(1) { with g = G[h] { f[g, h]() } }
}
