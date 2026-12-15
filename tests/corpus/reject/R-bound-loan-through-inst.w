// corpus.md §5.P.1 R-bound-loan-through-inst ❌ R-HandOut, R-Loan

// R-loan-state-cap-params one call deeper: `fn o[c: X, e: Rd]() -> Int { f[c, e]() }` forwards its two parameters to `fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }`. `o` is checked once under its default bounds and finds no error; its summary carries `f`'s loan pair (`e` lent, `c` entered) to its caller. `o[g, h]()` with `g = G[h]` is R-Loan at the call. Receiver-loan monitor (§8.9). R-loan-state-cap-params one call deeper: `o` forwards its unrelated parameters to `f`, so the loan pair `f` exports reaches the caller through `o`'s summary, and `c = G[h]`, `e = h` is R-Loan at `o[g, h]`.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn o[c: X, e: Rd]() -> Int { f[c, e]() }
fn main() -> Int { with h = H(1) { with g = G[h] { o[g, h]() } } }
