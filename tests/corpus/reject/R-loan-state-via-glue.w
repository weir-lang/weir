// corpus.md §5.O.4 R-loan-state-via-glue ❌ R-HandOut, R-Loan

// As R-loan-state-via-inst, where `destroy d` runs glue `drop[e: Rd] { e.bump() }` that resolves `Rd` to `h`: `check_destroy` called `cap_use` but not `state_loan` (§8.9). Receiver-loan monitor. `destroy d` runs glue that resolves `Rd` to `h` and bumps it while `p` borrows `h`'s state.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
struct D: destruct {} drop[e: Rd] { e.bump() }
fn main() -> Int { with h = H(1) { let d = D {}; let p = h.peek(); destroy d; *p } }
