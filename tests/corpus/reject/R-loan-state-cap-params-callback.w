// corpus.md §5.O.4 R-loan-state-cap-params-callback ❌ R-HandOut, R-Loan

// The same (as R-loan-state-cap-params) with a callback: `fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }` called as `f[h](|| -> Unit { h.bump() })`. `f` exports the loan on `e` live across `g` (`Loans::calls`); the caller rejects the closure it supplies, which enters `h`. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with h = H(1) { f[h](|| -> Unit { h.bump() }) } }
