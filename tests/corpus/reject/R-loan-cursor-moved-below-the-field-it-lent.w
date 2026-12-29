// corpus.md §5.K.208 R-loan-cursor-moved-below-the-field-it-lent ❌ R-Loan: a cursor is moved into the box of its own next node while a field beside that box is still lent
// Found by breaking the self-hosted check: with a mutant of `Lending::grows` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @7
//~ UNCHECKED outcome
struct N: destruct { v: Int, k: Int, next: Option<Box[home] N[home]> }
fn walk(h: &mut N[_]) -> Int { let w = h; let s = 0;
  loop { let q = &w.v; match &mut w.next { Some(n) => { w = &mut **n; }, None => { break } }; w.k = 1; s = s +% *q; }; s }
fn main[al: Alloc, fr: Free]() -> Int {
    let head = N { v: 1, k: 0, next: Some<Box[_] N[_]>(new[al] N { v: 2, k: 0, next: None<Box[_] N[_]>() }) };
    let r = walk(&mut head); destroy[fr] head; r }
