// corpus.md §5.K.15 R-loan-state-cap-param-self ❌ R-HandOut, R-Bound (decision 120: inference makes `e`'s bound `shared`, under which the body's R-Loan conflicts only with exclusive borrows and holds; the call supplying the exclusive `H` is R-Bound)

// `f` enters its own parameter `e` while `p` borrows `e`'s state: R-Loan inside `f` only, with no second report at the call as a loan of parameter 1 met by parameter 1; unchecked, receiver-loan. (kills `src/check/edges.rs:305:62: replace && with || in Checker<'p>::entry_check`)
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn f[e: Rd]() -> Int { let p = e.peek(); e.bump(); *p }
fn main() -> Int { with h = H(1) { f[h]() } }
//| fn f[e: Rd]() -> Int { let p = e.peek(); e.bump(); *p }
