// corpus.md §5.O.7 R-loan-inst-op-result-nested ❌ R-HandOut, R-Loan

// `handler W[v: Rd]` forwards `V[h]`, which forwards `H`. In `W`'s clause, `v`'s Δ_inst `h` is not in scope, so `op_deps` gives `v.peek()` `v`'s own state as a stand-in; the result is `OpResult::inst`, and in `main` `w.peek()` depends on the states of everything `w` reaches. `h.bump()` then meets the loan. Receiver-loan monitor. `W` forwards `V`, which forwards `H`: inside `W`'s clause `h` is not in scope, so `v`'s own state stands for it, and `main` maps it back to `H`'s.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
handler W[v: Rd] for Rd { tail peek() { v.peek() } tail bump() { v.bump() } }
fn main() -> Int { with h = H(1) { with v = V[h] { with w = W[v] { let p = w.peek(); h.bump(); *p } } } }
