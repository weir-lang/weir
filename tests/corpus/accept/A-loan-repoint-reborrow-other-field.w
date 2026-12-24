// corpus.md §5.S.2 A-loan-repoint-reborrow-other-field ✅ value 7: as R-loan-repoint-reborrow-one-path, twice in a row, with a borrow of `head.w`, which no write of `v` below any of the nodes lands on
//~ OUTCOME value 7
struct N: destruct { v: Int, w: Int, next: Option<Box[home] N[home]> }
fn main[fr: Free]() -> Int {
    let head = N { v: 1, w: 7, next: None<Box[_] N[_]>() };
    let at = &mut head;
    let first = &at.w;
    match &mut at.next { Some(n) => { at = &mut **n; }, None => () };
    match &mut at.next { Some(n) => { at = &mut **n; }, None => () };
    at.v = 20;
    let q = &mut at.v; *q = 21;
    let a = *first;
    destroy[fr] head;
    a
}
