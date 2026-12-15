// corpus.md §5.K.15 R-loan-shared-cap-params-excl ❌ R-HandOut, R-Loan, R-SharedState

// As R-loan-state-cap-params with a `shared` `H` whose `peek` lends `&mut` of its state: an exclusive borrow of a shared receiver is still exported as a loan on the parameter, and the caller supplying `g = G[h]`, `h` reports it as R-Loan; unchecked, receiver-loan. (kills `src/check/edges.rs:302:61: delete ! in Checker<'p>::entry_check`, `src/check/edges.rs:475:29: replace match guard excl with false in Checker<'p>::report_loan`)
//~ ERROR R-HandOut @9
//~ ERROR R-SharedState @9
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &mut Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd shared { tail peek() { &mut self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn main() -> Int { with h = H(1) { with g = G[h] { f[g, h]() } } }
//| fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
