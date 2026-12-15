// corpus.md §5.K.15 R-loan-inst-caps-alias-finally ❌ R-HandOut, R-Loan
// R-loan-inst-caps-alias with the loan in `finally`: `Z`'s published `finally` effect holds a loan of parameter 1 met by an entry of parameter 2, checked against the instances the `with` supplies (`site_loans`), which alias: R-Loan at the `with` (decision 334). Neighbour: A-loan-inst-caps-distinct-finally. Unchecked, receiver-loan.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { 0 } finally { let p = e.peek(); f.bump(); let v = *p; event("fin"); () } }
fn main() -> Int { with h = H(1) { with z = Z[h, h] { z.u() } } }
