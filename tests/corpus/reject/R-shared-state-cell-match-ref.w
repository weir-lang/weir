// corpus.md §5.R.4 R-shared-state-cell-match-ref ❌ R-SharedState, R-ShapeStable: `match &self.e` whose binder borrows the payload of a `mut` enum field in a clause of a `shared` handler
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): the scrutinee `&self.e` borrows the cell, so its binder `p` would too: R-SharedState at the scrutinee. R-ShapeStable at the pattern decides it independently (a borrow into an enum payload through a path another clause may rewrite, the shape-stable rule's own case). `match self.e`, a copy, is accepted. A type rule: the unchecked run reads 3 with no monitor firing (no UNCHECKED line).
//~ ERROR R-SharedState @8
//~ ERROR R-ShapeStable @8
enum Slot: forget copy { Full(Int), Empty }
effect E { tail op get() -> Int; tail op set(v: Int) -> Unit; }
handler H(mut e: Slot) for E shared {
    tail get() { match &self.e { Full(p) => *p, Empty => 0 } }
    tail set(v: Int) { self.e = Full(v) }
}
fn main() -> Int { with h = H(Empty) { h.set(3); h.get() } }
