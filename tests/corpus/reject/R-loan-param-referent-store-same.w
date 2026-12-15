// corpus.md §5.O.7 R-loan-param-referent-store-same ❌ R-HandOut, R-Bound

// R-loan-param-referent-store through one capability: `g` stores `b.peek()` into `*q` and then enters `b`. Blamed on the receiver: `H` is not `shared` (R-Loan, Blame; decision 470). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn g[b: Rd](q: &mut &Int) -> Unit { *q = b.peek(); b.bump(); }
fn f[b: Rd]() -> Int { let y = 0; let q = &y; g[b](&mut q); *q }
fn main() -> Int { with h = H(1) { f[h]() } }
