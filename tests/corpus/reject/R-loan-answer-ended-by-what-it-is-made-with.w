// corpus.md §5.D.1 R-loan-answer-ended-by-what-it-is-made-with ❌ R-Loan: `w: w` ends the borrow that `ro(w)` took, and both leave in the value that `mk` answers
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn ro(x: &mut Int) -> &Int { &*x }
fn mk(w: &mut Int) -> S { S { p: ro(w), w: w } }
fn take(s: S) -> Int { *s.w = 5; *s.p }
fn main() -> Int { let o = 1; take(mk(&mut o)) }
