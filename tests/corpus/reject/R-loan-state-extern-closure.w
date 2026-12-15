// corpus.md §5.O.4 R-loan-state-extern-closure ❌ R-HandOut, R-Loan

// As R-loan-state-closure-arg, with the closure handed to an `extern "C"` that calls it. Receiver-loan monitor. A closure handed to an extern enters `h` while `p` borrows its state.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
extern "C" fn call(f: fn() -> Unit) -> Unit { f() }
fn main() -> Int { with h = H(1) { let p = h.peek(); call(|| -> Unit { h.bump() }); *p } }
