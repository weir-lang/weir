// corpus.md §5.K.208 A-loan-cursor-writes-beside-the-field-it-lent ✅ R-Loan: a cursor's field is lent, another field of it written, and the cursor moves on to another struct after both (value 5)
// Found by breaking the self-hosted check: with a mutant of `below_cursor` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 5
struct W: forget { a: Int, b: Int, c: Int }
struct T: forget { l: W, r: W }
fn main() -> Int { let t = T { l: W { a: 1, b: 2, c: 3 }, r: W { a: 4, b: 5, c: 6 } }; let w = &mut t.l; let s = 0;
  for i in 0..2 { let q = &w.a; w.b = 9; s = s +% *q; if i == 0 { w = &mut t.r; } else { () } }; s }
