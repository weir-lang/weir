// corpus.md §5.K.155 R-loan-weak-repoint-keeps-old ❌ R-Loan: `*r = &mut **n` in one arm: `*r` may still point at `head`, so `(**r).v = 20` ends the loan `first` holds (R-Store clause 9; decision 16260)
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct N: destruct { v: Int, w: Int, next: Option<Box[home] N[home]> }
fn main[fr: Free]() -> Int { let head = N { v: 1, w: 1, next: None<Box[_] N[_]>() };
  let i1: &mut N = &mut head; let r: &mut &mut N = &mut i1; let first = &(*(*r)).v; match &mut (*(*r)).next { Some(n) => { (*r) = &mut **n; }, None => () };
 (*(*r)).v = 20; let z9 = *first;  destroy[fr] head; z9 }
