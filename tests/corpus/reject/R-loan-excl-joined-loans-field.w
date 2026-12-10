// corpus.md §5.S.2 R-loan-excl-joined-loans-field ❌ R-Loan `let cur = if k == 1 { &mut s.c } else { &mut t }; let q = &s.c.y; (*cur).y = 5; *q`: the write may land in `s.c.y`
// A borrow holding two loans of its own was given its storage's whole place, so a field read through it got a path below the storage's root (decision 1311). Static only: `*q` reads 5 where the freeze promises 2.
//~ ERROR R-Loan @12
struct T: forget { x: Int, y: Int }
struct S: forget { c: T, d: Int }
fn main() -> Int {
    let s = S { c: T { x: 1, y: 2 }, d: 3 };
    let t = T { x: 4, y: 6 };
    let k = 1;
    let cur = if k == 1 { &mut s.c } else { &mut t };
    let q = &s.c.y;
    (*cur).y = 5;
    *q
}
