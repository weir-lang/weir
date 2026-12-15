// corpus.md §5.O.4 R-loan-callback-cap-param-inst-lent ❌ R-HandOut, R-Loan: A-loan-callback-cap-param-inst-unlent where the instance supplied hands out its Δ_inst's state (`peek` returns `d.tick()`), which the closure enters: the loan `f` holds across its call of `g` may be of `d`'s state (R-Loan clause 3; decision 5070)
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; }
effect Ct { tail op tick() -> &Int; }
handler D(mut t: Int) for Ct { tail tick() { self.t = self.t +% 1; &self.t } }
handler H[d: Ct](n: Int) for Rd { tail peek() { d.tick() } }
fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with d = D(0) { with h = H[d](7) { f[h](|| -> Unit { let q = d.tick(); () }) } } }
