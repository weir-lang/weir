// corpus.md §5.S.6 R-noalias-handler-state ❌ R-Loan: an `&mut` of a handler state field handed beside a closure writing it through a copy (decision 7973)
// `&mut self.k` borrows handler state (`Slot::Inst`). Unchecked, `g` writes `k` through `a`, `f()` writes it through `b`, and `g` reads it through `a`: `noalias` on handler state.
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
effect E { tail op run() -> Int; }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
handler H(mut k: Int) for E { tail run() { let a = &mut self.k; let b = a; g(a, || -> Unit { *b = 2 }) } }
fn main() -> Int { with e = H(0) { e.run() } }
