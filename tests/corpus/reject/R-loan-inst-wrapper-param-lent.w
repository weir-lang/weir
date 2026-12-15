// corpus.md §5.O.7 R-loan-inst-wrapper-param-lent ❌ R-HandOut, R-Loan

// R-loan-inst-op-result-params one call deeper, through a wrapper `g` installs over its own parameter: `fn g[a: Rd, b: Rd]() -> Int { with w = V[a] { f[w, b]() } }`. `f`'s loan of `w`'s state may be a loan of `a`'s, where `f` enters `b`; `g` passed the pair on as `(w, b)`, which names no parameter of `g`, so its summary lost it, and `main` supplies `h` for both (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd, b: Rd]() -> Int { let p = a.peek(); b.bump(); *p }
fn g[a: Rd, b: Rd]() -> Int { with w = V[a] { f[w, b]() } }
fn main() -> Int { with h = H(1) { g[h, h]() } }
