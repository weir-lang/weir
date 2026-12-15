// corpus.md §5.O.4 R-loan-state-glue-cap-params ❌ R-HandOut, R-Loan

// R-loan-state-cap-params in drop glue: `drop[c: X, e: Rd] { let p = e.peek(); c.x(); let y = *p; () }` destroyed as `destroy[g, h] d` with `g = G[h]`. Glue capability parameters are instances with a state, like a function's, and the glue's summary exports its loans, which the destroy site checks against what it supplies (decision 114). Receiver-loan monitor. R-loan-state-cap-params in drop glue: `destroy[g, h] d` supplies `c = G[h]`, `e = h`, so the glue's `c.x()` enters `e` while `p` borrows its state.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
struct D: destruct { v: Int } drop[c: X, e: Rd] { let p = e.peek(); c.x(); let y = *p; () }
fn main() -> Int { with h = H(1) { with g = G[h] { let d = D { v: 1 }; destroy[g, h] d; 0 } } }
