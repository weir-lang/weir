// corpus.md §5.S R-loan-inst-across-resume ❌ R-HandOut, R-Bound

// `H`'s clause holds `p = e.peek()`, a borrow of its Δ_inst capability `e`'s state, across `resume`, and the resumed body performs `e.bump()` before the clause reads `*p`. `resume` lends the body Δ_inst, so it is a use of `e` (R-Loan, decision 146); `H`'s bound on `e` would need `shared`, which `E` is not, so the `with` is R-Bound. Unchecked, receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler E(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect P { once op park() -> Int; }
handler H[e: Rd, al: Alloc] for P { once park() cont k { let p = e.peek(); let r = resume k(1); *p +% r } }
fn main[al: Alloc]() -> Int { with e = E(1) { with h = H[e, al] { let x = h.park(); e.bump(); x } } }
