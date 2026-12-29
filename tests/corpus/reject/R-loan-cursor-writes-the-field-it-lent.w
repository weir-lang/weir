// corpus.md §5.K.208 R-loan-cursor-writes-the-field-it-lent ❌ R-Loan: a cursor's field is lent and then written through the cursor, which moves on to another struct after both
// Found by breaking the self-hosted check: with a mutant of `Lending::beside` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct W: forget { a: Int, b: Int, c: Int }
struct T: forget { l: W, r: W }
fn main() -> Int { let t = T { l: W { a: 1, b: 2, c: 3 }, r: W { a: 4, b: 5, c: 6 } }; let w = &mut t.l; let s = 0;
  for i in 0..2 { let q = &w.a; w.a = 9; s = s +% *q; if i == 0 { w = &mut t.r; } else { () } }; s }
