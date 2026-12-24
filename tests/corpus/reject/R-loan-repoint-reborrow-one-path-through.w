// corpus.md §5.S.2 R-loan-repoint-reborrow-one-path-through ❌ R-Loan: as R-loan-repoint-reborrow-one-path, an `&mut at.v` taken after the join in place of the write
// It lends `v` below either node, at the same steps (R-Loan clause 29; decision 15836).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct N: destruct { v: Int, next: Option<Box[home] N[home]> }
fn main[fr: Free]() -> Int {
    let head = N { v: 1, next: None<Box[_] N[_]>() };
    let at = &mut head;
    let first = &at.v;
    match &mut at.next { Some(n) => { at = &mut **n; }, None => () };
    let q = &mut at.v; *q = 20; let a = *first;
    destroy[fr] head;
    a
}
