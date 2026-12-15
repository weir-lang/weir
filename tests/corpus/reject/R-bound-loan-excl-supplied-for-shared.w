// corpus.md §5.P.1 R-bound-loan-excl-supplied-for-shared ❌ R-HandOut, R-Bound

// As A-bound-loan-shared with the exclusive `H`: R-Bound at `o[h]()`, with a note that `o` needs `shared` for `e` because of `f`'s bound. Unchecked, `p` is read after `bump` entered `H` (receiver-loan monitor).
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
pub fn f[e: Rd shared any]() -> Int { let p = e.peek(); e.bump(); *p }
fn o[e: Rd]() -> Int { f[e]() }
fn main() -> Int { with h = H(1) { o[h]() } }
