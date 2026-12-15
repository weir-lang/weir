// corpus.md §5.O.7 R-loan-inst-wrapper-param-entered ❌ R-HandOut, R-Loan

// R-loan-state-cap-params one call deeper, the entered side through a wrapper: `fn g[a: Rd, b: Rd]() -> Int { with z = G[b] { f[z, a]() } }`. `f` lends `a`'s state where it enters `z`, which enters `b`; `g` passed the pair on as `(a, z)`, not `(a, b)`, and `main` supplies `h` for both (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn g[a: Rd, b: Rd]() -> Int { with z = G[b] { f[z, a]() } }
fn main() -> Int { with h = H(1) { g[h, h]() } }
