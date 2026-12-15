// corpus.md §5.K.14 R-shared-recv-mut-op-result ❌ R-HandOut, R-Loan, R-SharedState

// `p`, an exclusive guard of a `shared` handler's state from an op result, is held while `bump` enters another clause. (kills `src/check/edges.rs:226:33: replace match guard excl with false in Checker<'p>::state_loan`)
//~ ERROR R-HandOut @9
//~ ERROR R-SharedState @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &mut Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd shared { tail peek() { &mut self.n } tail bump() { event("bump") } }
fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p } }
//| effect Rd { tail op peek() -> &mut Int; tail op bump() -> Unit; }
//| handler H(n: Int): shared for Rd { tail peek() { &mut self.n } tail bump() { event("bump") } }
//| fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p } }
