// corpus.md §5.K.14 R-loan-closure-call ❌ R-HandOut, R-Loan

// Calling a closure that performs on `h` enters `h`'s clauses while `p` borrows its state. (kills `src/check/edges.rs:245:9: replace Checker<'p>::loan_uses with ()`; `src/check/edges.rs:247:36: replace match guard uids.contains(&c.uid) with false in Checker<'p>::loan_uses`)
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn main() -> Int { with h = H(1) { let f = || -> Unit { h.bump() }; let p = h.peek(); f(); *p } }
//| fn main() -> Int { with h = H(1) { let f = || -> Unit { h.bump() }; let p = h.peek(); f(); *p } }
