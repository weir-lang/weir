// corpus.md §5.D.1 R-loan-mut-field-stored-back ❌ R-Loan: `s.w = &mut *s.w` leaves `s` as it was, so `&mut a.x` handed beside `s.p`, a borrow of `a.x`, is still refused
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Int }
fn both(x: &mut Int, y: &Int) -> Int { *x = 5; *y }
fn main() -> Int { let a = P { x: 1, y: 2 }; let s = S { p: &a.x, w: &mut a.y }; s.w = &mut *s.w; both(&mut a.x, s.p) }
