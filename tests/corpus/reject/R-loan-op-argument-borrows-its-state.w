// corpus.md §5.K.207 R-loan-op-argument-borrows-its-state ❌ R-Loan: `c.a(c.b())`: the argument borrows the state of `c`, which the clause of `a` may write while it holds the borrow
// A capability parameter: what its handler lends is not known.
//~ ERROR R-Loan @7
//~ UNCHECKED violation receiver-loan
effect E { tail op a(p: &Int) -> Int; tail op b() -> &Int; }
handler H(n: Int, mut m: Int) for E { tail a(p: &Int) { self.m = 9; *p } tail b() { &self.n } }
fn g[c: E]() -> Int { c.a(c.b()) }
fn main() -> Int { with c = H(1, 2) { g[c]() } }
