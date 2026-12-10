// corpus.md §5.R.4 R-shared-state-cell-ref ❌ R-SharedState: `&self.n` of a `mut` field in a clause of a `shared` handler
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): the borrow is refused at `&self.n` whether or not anything writes `n` while it is held, a type rule as W-Type's are, so the unchecked run reads 2 with no monitor firing (no UNCHECKED line). Read by copy, `let c = self.n`, it is accepted (A-shared-state-cell-by-value).
//~ ERROR R-SharedState @6
effect E { tail op get() -> Int; tail op bump() -> Unit; }
handler H(mut n: Int) for E shared {
    tail get() { let p = &self.n; *p }
    tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int { with h = H(1) { h.bump(); h.get() } }
