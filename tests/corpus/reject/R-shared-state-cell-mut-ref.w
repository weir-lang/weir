// corpus.md §5.R.4 R-shared-state-cell-mut-ref ❌ R-SharedState: `&mut self.n` of a `mut` field handed to a callee from a clause of a `shared` handler
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): no clause of a `shared` handler borrows its `mut` field, exclusively either, so the clause writes `n` by assignment of a copy it changed (A-shared-state-cell-by-value) or its receiver is exclusive (A-shared-state-cell-exclusive-receiver). A type rule: the unchecked run returns 2 with no monitor firing (no UNCHECKED line).
//~ ERROR R-SharedState @6
fn put(q: &mut Int, d: Int) -> Unit { *q = *q +% d }
effect E { tail op bump() -> Int; }
handler H(mut n: Int) for E shared { tail bump() { put(&mut self.n, 1); self.n } }
fn main() -> Int { with h = H(1) { h.bump() } }
