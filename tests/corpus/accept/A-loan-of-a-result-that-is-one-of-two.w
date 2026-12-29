// corpus.md §5.K.208 A-loan-of-a-result-that-is-one-of-two ✅ R-Loan: `w` is one of two parameters lent `&mut`, one field of it is lent and the other written (value 1)
// Found by breaking the self-hosted check: with a mutant of `result` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 1
struct W: forget { a: Int, b: Int }
fn f(x: &mut W, y: &mut W, c: Bool) -> &mut W { if c { x } else { y } }
fn main() -> Int { let x = W { a: 1, b: 2 }; let y = W { a: 3, b: 4 }; let w = f(&mut x, &mut y, true); let q = &w.a; w.b = 5; *q }
