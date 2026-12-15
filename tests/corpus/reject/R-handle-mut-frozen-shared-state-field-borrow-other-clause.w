// corpus.md §5.S.2 R-handle-mut-frozen-shared-state-field-borrow-other-clause ❌ W-Type, R-SharedState, R-HandOut: a `shared` handler's op lends `&self.m`, a borrow of its state holding the `&mut x`; another clause writes `*self.m`, then `**p` reads through the lent borrow, which nothing observes: rejected all the same
// Formerly A-frozen-shared-state-field-borrow-other-clause, value 2, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR R-HandOut @7
//~ ERROR R-SharedState @7
//~ ERROR W-Type @7
effect Rd { tail op peek() -> &&mut Int; tail op bump() -> Unit; }
handler S(mut m: &mut Int) for Rd shared { tail peek() { &self.m } tail bump() { *self.m = *self.m +% 1 } }
fn main() -> Int { let x = 1; with h = S(&mut x) { let p = h.peek(); h.bump(); **p } }
