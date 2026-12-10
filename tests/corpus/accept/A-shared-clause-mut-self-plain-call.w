// corpus.md §5.K.22 A-shared-clause-mut-self-plain-call ✅ A `shared` clause keeps `w`, a closure writing `self.n`, live across a call that reaches no scheduling point: no task can start there (R-Loan, decision 281; value 2). It kept `&mut self.n`, a borrow of a `mut` field, a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062); a closure writing `self` is the borrow of the state a `shared` clause still holds.
//~ OUTCOME value 2
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump shared { tail bump() { let w = |q: Int| -> Unit { self.n = self.n +% q }; let q = one(); w(q); self.n } }
fn one() -> Int { 1 }
fn main() -> Int { with c = H(1) { c.bump() } }
