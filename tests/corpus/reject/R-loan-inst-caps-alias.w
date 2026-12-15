// corpus.md §5.K.15 R-loan-inst-caps-alias ❌ R-HandOut, R-Loan

// A clause borrows the state of its `[caps]` capability `e` and enters `f`; `main` installs `Z[h, h]`. Handler-local code saw Δ_inst capabilities with no state node, so `entry_check` skipped them; each Δ_inst instance now has one (decision 116). `Z`'s published facts hold a loan of parameter 1 met by an entry of parameter 2, checked against the instances the `with` supplies, which alias: R-Loan at the `with` (`site_loans`, decision 334). Unchecked, receiver-loan.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { let p = e.peek(); f.bump(); *p } }
fn main() -> Int { with h = H(1) { with z = Z[h, h] { z.u() } } }
//| handler Z[e: Rd, f: Rd] for U { tail u() { let p = e.peek(); f.bump(); *p } }
