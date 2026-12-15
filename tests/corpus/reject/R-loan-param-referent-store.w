// corpus.md §5.O.7 R-loan-param-referent-store ❌ R-HandOut, R-Loan

// `g` stores, through `a.put(q)`, a loan of `h`'s state (`V2`'s Δ_inst) into `*q`, the caller's storage, and then `b.bump()` enters `h`: the loan is held after `g` returns, so it meets the entry whatever `g` itself uses later (mutation finding on R-loan-inst-shared-wrapper-store, `stmt-closure > stmt-sink > stmt-guard`; decision 470). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @13
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect Put { tail op put(m: &mut &Int) -> Unit; }
handler V2[h: Rd] for Put shared { tail put(m: &mut &Int) { *m = h.peek() } }
fn g[a: Put, b: Rd](q: &mut &Int) -> Unit { a.put(q); b.bump(); }
fn f[a: Put, b: Rd]() -> Int { let y = 0; let q = &y; g[a, b](&mut q); *q }
fn main() -> Int { with h = H(1) { with w = V2[h] { f[w, h]() } } }
