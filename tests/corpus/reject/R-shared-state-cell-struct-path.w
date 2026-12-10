// corpus.md §5.R.4 R-shared-state-cell-struct-path ❌ R-SharedState: `&self.s.a`, a path through the struct in a `mut` field, in a clause of a `shared` handler
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): the cell is the whole `mut` field's storage, its fields and elements and what its boxes hold, so a borrow of `self.s.a` is a borrow of the cell `self.s`, which the message names. A type rule: the unchecked run reads 2 with no monitor firing (no UNCHECKED line). `replace(&mut self.s, …)` is accepted (A-shared-state-cell-by-value).
//~ ERROR R-SharedState @7
struct S: forget copy { a: Int, b: Int }
effect E { tail op get() -> Int; tail op bump() -> Unit; }
handler H(mut s: S) for E shared {
    tail get() { let p = &self.s.a; *p }
    tail bump() { self.s.a = self.s.a +% 1 }
}
fn main() -> Int { with h = H(S { a: 1, b: 2 }) { h.bump(); h.get() } }
