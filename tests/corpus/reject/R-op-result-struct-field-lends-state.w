// corpus.md §5.K.45 R-op-result-struct-field-lends-state ❌ R-HandOut, R-Loan: an op returning a struct whose field is `&A` may lend a handler state holding an `A`; the clause does, and a perform that writes the state while the result is held is R-Loan
// `borrow_targets` walks a struct result's fields, so `W { p: &A }` may point at the state's `A` (decision 647).
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
struct A: forget copy { x: Int }
struct W: forget copy { p: &A }
effect E { tail op get() -> W; tail op bump() -> Unit; }
handler H(mut a: A) for E { tail get() { W { p: &self.a } } tail bump() { self.a.x = self.a.x +% 1; } }
fn main() -> Int {
    with h = H(A { x: 3 }) { let w = h.get(); h.bump(); w.p.x }
}
