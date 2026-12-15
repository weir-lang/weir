// corpus.md §5.O.4 R-loan-state-cap-params ❌ R-HandOut, R-Loan

// `fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }` called as `f[g, h]()` with `g = G[h]`: inside `f`, `c`'s Δ_inst is unknown, and `InstSummary` had no (loaned, entered) pair for the caller to check, as `cap_reenters` is for R-NoReentry (§8.9). Receiver-loan monitor. Rejected at the call, from `InstSummary::loans`. Inside `f`, `c` and `e` are unrelated; the caller supplies `c = G[h]`, `e = h`, so `c.x()` enters `e` while `p` borrows its state.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn main() -> Int { with h = H(1) { with g = G[h] { f[g, h]() } } }
