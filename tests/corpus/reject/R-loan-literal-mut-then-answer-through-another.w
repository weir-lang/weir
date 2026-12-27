// corpus.md §5.D.1 R-loan-literal-mut-then-answer-through-another ❌ R-Loan: the answer that the second field holds is a shared borrow taken through a new `&mut a`, which ends the `&mut a` of the first field
//~ ERROR R-Loan @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct W: forget { w: &mut Int }
struct B: forget { a: &mut W, p: &Int }
fn both(b: B) -> Int { *b.a.w = 5; *b.p }
fn seen(w: &mut W) -> &Int { &*w.w }
fn f(a: W) -> Int { both(B { a: &mut a, p: seen(&mut a) }) }
fn g(a: &mut W) -> Int { both(B { a: &mut *a, p: seen(&mut *a) }) }
fn main() -> Int { let n = 1; f(W { w: &mut n }) }
