// corpus.md §5.O.4 A-loan-state-cap-params-inst-unlent ✅ R-loan-state-cap-params' neighbour: the capability supplied for `c` enters only the Δ_inst of the instance supplied for `e`, whose ops hand out no Δ_inst state and whose clauses reach no scheduling point, so `f`'s loan of `e`'s state is of that instance alone

// `fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }` records the loan of `e`'s state where `c` is entered: inside `f`, a borrow through `e` may be of `e`'s state or of a Δ_inst's (R-Loan clause 3). Here `e = h`, `H[d](7)`, given `d` and lending only its own `n` (`peek`'s declared result, R-HandOut clause 4: `Ct`'s ops hand out nothing), with no clause that may reach a scheduling point, so the loan is of `h`'s state alone, and `c = g`, `G[d]`, enters `d`, which writes only its own `t` (`handed_lent`). It was R-Loan at `f[g, h]()`: the loan was taken as one of `d`'s state too. This is `with Durable::<Shop>`'s shape, `Store` given an `Alloc` that `JournalFile` enters. Value 7.
//~ OUTCOME value 7
effect Rd { tail op peek() -> &Int; }
effect Ct { tail op tick() -> Unit; }
handler D(mut t: Int) for Ct { tail tick() { self.t = self.t +% 1 } }
handler H[d: Ct](n: Int) for Rd { tail peek() { d.tick(); &self.n } }
effect X { tail op x() -> Unit; }
handler G[d: Ct] for X { tail x() { d.tick() } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn main() -> Int { with d = D(0) { with h = H[d](7) { with g = G[d] { f[g, h]() } } } }
