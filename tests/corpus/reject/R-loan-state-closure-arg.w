// corpus.md §5.O.4 R-loan-state-closure-arg ❌ R-HandOut, R-Loan

// `run(|| -> Unit { h.bump() })` while `p` borrows `h`'s state, for `fn run(g: fn() -> Unit) -> Unit { g() }`: a call enters what the closures it is handed enter. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
fn run(g: fn() -> Unit) -> Unit { g() }
fn main() -> Int { with h = H(1) { let p = h.peek(); run(|| -> Unit { h.bump() }); *p } }
