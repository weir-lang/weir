// corpus.md §5.S.2 R-frozen-shared-state-reborrow ❌ R-SharedState, R-HandOut: R-frozen-shared-state-written-through-field with the op's result reborrowed before another clause writes `self.m`: `peek` borrows the `mut` field `self.m`, a cell no `shared` clause borrows
// Was the accept case A-frozen-shared-state-reborrow (value 2), which showed a borrow made through a borrow of handler state (`Past::State`, `Zone::state`) reading the 2 `bump` wrote after `bump` entered a clause (`M::through`, decision 7105; R-Loan clause 4; decision 6582). Since R-SharedState clause 8 (design decision 87; decisions 8061, 8063) a `shared` clause reads a `mut` field by copy and borrows it nowhere, so `&self.m` is R-SharedState whether or not anything writes it: a type rule, as W-Type's are, and the unchecked run still reads 2 with no monitor firing (no UNCHECKED line). A borrow of a `mut` field `finally` takes and reads after a clause wrote it is accepted: A-shared-state-cell-finally-borrow.
//~ ERROR R-HandOut @6
//~ ERROR R-SharedState @6
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(mut m: Int) for Rd shared { tail peek() { &self.m } tail bump() { self.m = self.m +% 1 } }
fn main() -> Int { with h = S(1) { let p = h.peek(); let s = &*p; h.bump(); *s } }
