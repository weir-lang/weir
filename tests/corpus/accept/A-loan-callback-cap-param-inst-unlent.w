// corpus.md §5.O.4 A-loan-callback-cap-param-inst-unlent ✅ R-Loan: a callee holds a loan of a capability parameter's state across a call of its callback parameter, and the closure supplied for it enters only the Δ_inst of the instance supplied, whose ops hand out no Δ_inst state: the loan is of that instance alone (R-Loan clause 3; decision 5070; formerly R-Loan)
// `f` records `loan of e across calls of g`: inside `f`, a borrow through `e` may be of `e`'s state or of a Δ_inst's. Here `e = h`, `H[d](7)`, whose `peek` lends only its own `n` (`Ct`'s ops hand out nothing), so the call reads the record as it reads a pair (A-loan-state-cap-params-inst-unlent, decision 4930): a loan of `h`'s state, which the closure, entering `d`, does not enter. Value 7.
//~ OUTCOME value 7
effect Rd { tail op peek() -> &Int; }
effect Ct { tail op tick() -> Unit; }
handler D(mut t: Int) for Ct { tail tick() { self.t = self.t +% 1 } }
handler H[d: Ct](n: Int) for Rd { tail peek() { d.tick(); &self.n } }
fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with d = D(0) { with h = H[d](7) { f[h](|| -> Unit { d.tick() }) } } }
