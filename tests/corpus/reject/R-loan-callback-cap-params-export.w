// corpus.md §5.K.15 R-loan-callback-cap-params-export ❌ R-HandOut, R-Loan

// `f` holds a loan of `e` across `g()`; `k` supplies a closure entering its other parameter `c`, so `k` exports the pair to its caller, and `main` supplies `c = G[h]`, `e = h`; unchecked, receiver-loan. (kills `src/check/calls.rs:1256:62: replace != with == in Checker<'p>::callback_loans`)
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { e.bump() } }
fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn k[e: Rd, c: X]() -> Int { f[e](|| -> Unit { c.x() }) }
fn main() -> Int { with h = H(1) { with g = G[h] { k[h, g]() } } }
//| fn k[e: Rd, c: X]() -> Int { f[e](|| -> Unit { c.x() }) }
