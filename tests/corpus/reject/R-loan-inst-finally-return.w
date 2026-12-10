// corpus.md §5.S.2 R-loan-inst-finally-return ❌ R-Loan: a `return` value borrowing `(*p).a` crosses a `with` exit whose `finally` writes `(*p).a` through the state's `&mut` (hole 6580)
// As R-loan-inst-finally-result, through a `return`: the exit value is held while the crossed `with`'s exit runs, so its loan ends there and the result holds it.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct P: forget { a: Int, b: Int }
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut P) -> &Int {
    with h = B(&mut (*p).a) { h.bump(); return &(*p).a }
}
fn main() -> Int { let s = P { a: 0, b: 0 }; let w = f(&mut s); *w }
