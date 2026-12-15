// corpus.md §5.O.7 R-loan-inst-shared-wrapper-callback ❌ R-HandOut, R-Loan

// `fn f[a: Rd](k: fn() -> Unit) -> Int { let p = a.peek(); k(); *p }` called as `f[w](|| -> Unit { h.bump() })` with the `shared` `w = V[h]`: the loan `f` holds across its callback is of the exclusive `h`'s state, which the closure enters (decision 294). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd shared { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd](k: fn() -> Unit) -> Int { let p = a.peek(); k(); *p }
fn main() -> Int { with h = H(1) { with w = V[h] { f[w](|| -> Unit { h.bump() }) } } }
