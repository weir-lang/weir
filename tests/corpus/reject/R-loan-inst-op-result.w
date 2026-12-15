// corpus.md §5.O.7 R-loan-inst-op-result ❌ R-HandOut, R-Loan

// `handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }` over `h = H(1)`, whose `peek` returns `&self.n`. `let p = w.peek(); w.bump(); *p`: `p` borrows `H`'s state, and `w.bump()` enters `h`. The result of `V`'s clause reached `h`'s state node in `V`'s handler-local code, but `clause_escape` recorded it as `deps` (what `V`'s fields borrow), and the perform site turned that into the origins of `w`'s instance node, which name `h`'s instance, not its state. `OpResult::inst` now records it, and `op_deps` gives the result the state nodes of `w`'s Δ_inst (§8.9). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn main() -> Int { with h = H(1) { with w = V[h] { let p = w.peek(); w.bump(); *p } } }
