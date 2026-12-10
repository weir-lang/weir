// corpus.md §5.S.6 R-noalias-store-whole-state ❌ R-Loan: an `&mut` of a handler state struct's field handed beside a closure storing a new struct over the state field (decision 7975)
// As R-noalias-store-whole-cell, the store into handler state (`Slot::Inst`): unchecked, `f()` stores a new `P` in `self.s` and writes its `v`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
effect E { tail op run() -> Int; }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
handler H(mut s: P) for E { tail run() { let a = &mut self.s.v; let b = &mut self.s; g(a, || -> Unit { *b = P { v: 2, w: 2 }; (*b).v = 3 }) } }
fn main() -> Int { with e = H(P { v: 0, w: 0 }) { e.run() } }
