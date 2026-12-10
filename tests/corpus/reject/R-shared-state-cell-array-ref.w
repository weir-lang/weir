// corpus.md §5.R.4 R-shared-state-cell-array-ref ❌ R-SharedState: `array_ref(&self.v, 0usize)` of a `mut` array field in a clause of a `shared` handler
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): a built-in's borrow operand is judged by whether its result may hold a borrow, so `array_ref`, whose result borrows the element, is refused at its `&self.v`, while `array_get` (a copy out) and `array_replace` (written in, the old value out) are accepted (A-shared-state-cell-by-value). A type rule: the unchecked run reads 5 with no monitor firing (no UNCHECKED line).
//~ ERROR R-SharedState @6
effect E { tail op get() -> Int; tail op bump() -> Unit; }
handler H(mut v: Array[2] Int) for E shared {
    tail get() { let p = array_ref(&self.v, 0usize); *p }
    tail bump() { self.v = [5, 6] }
}
fn main() -> Int { with h = H([1, 2]) { h.bump(); h.get() } }
