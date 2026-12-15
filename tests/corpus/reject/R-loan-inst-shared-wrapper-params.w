// corpus.md §5.O.7 R-loan-inst-shared-wrapper-params ❌ R-HandOut, R-Loan

// R-loan-inst-op-result-params with `V` `shared` (mutation finding N08, `handler-attr@shared`): `f`'s loan of `a`'s state is a loan of `h`'s, through `V`'s `peek`, and `h` is exclusive. A loan conflicts in the mode of the instance whose state it borrows, never that of the capability it was taken through (decision 294): the call blamed the loan on `w`'s `shared` receiver and let it pass. Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd shared { tail peek() { h.peek() } tail bump() { h.bump() } }
fn f[a: Rd, b: Rd]() -> Int { let p = a.peek(); b.bump(); *p }
fn main() -> Int { with h = H(1) { with w = V[h] { f[w, h]() } } }
