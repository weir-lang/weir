// corpus.md §5.S.2 A-loan-repoint-list-cursor ✅ value 20: a cursor walks a list to its last node and writes there, with no other borrow of the list held across the walk
//~ OUTCOME value 20
struct N: destruct { v: Int, next: Option<Box[home] N[home]> }
fn main[al: Alloc, fr: Free]() -> Int {
    let head = N { v: 1, next: Some<Box[_] N[_]>(new[al] N { v: 2, next: None<Box[_] N[_]>() }) };
    let at = &mut head;
    loop {
        at.v = at.v +% 1;
        match &mut at.next { Some(n) => { at = &mut **n; }, None => { break } };
    };
    at.v = 20;
    let a = at.v;
    destroy[fr] head;
    a
}
