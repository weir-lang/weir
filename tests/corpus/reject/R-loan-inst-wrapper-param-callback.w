// corpus.md §5.O.7 R-loan-inst-wrapper-param-callback ❌ R-HandOut, R-Loan

// `fn g[a: Rd](k: fn() -> Unit) -> Int { with w = V[a] { f[w](k) } }` with `f` holding a loan of `w`'s state across `k()`: the loan may be of `a`'s, so `g`'s summary must say so for `a`, not for `w`; `main`'s closure enters `h`, supplied for `a` (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd](k: fn() -> Unit) -> Int { let p = a.peek(); k(); *p }
fn g[a: Rd](k: fn() -> Unit) -> Int { with w = V[a] { f[w](k) } }
fn main() -> Int { with h = H(1) { g[h](|| -> Unit { h.bump() }) } }
