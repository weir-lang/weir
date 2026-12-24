// corpus.md §5.S.2 R-loan-repoint-reborrow-one-path ❌ R-Loan: a cursor is re-pointed on one path, by a reborrow through its old value, so the write through it after the join may land on `head.v`, which `first` borrows
// The new loan refines the old one, but on the path with no next node `at` still holds the old one alone (R-Loan clause 29; decision 15836).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct N: destruct { v: Int, next: Option<Box[home] N[home]> }
fn main[fr: Free]() -> Int {
    let head = N { v: 1, next: None<Box[_] N[_]>() };
    let at = &mut head;
    let first = &at.v;
    match &mut at.next { Some(n) => { at = &mut **n; }, None => () };
    at.v = 20; let a = *first;
    destroy[fr] head;
    a
}
