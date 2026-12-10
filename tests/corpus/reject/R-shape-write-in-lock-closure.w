// corpus.md §5.T R-shape-write-in-lock-closure ❌ R-Loan
// Inside a `with_lock` callback, writing `*x` ends the payload borrow of `match &mut *x`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main[l: Lock]() -> Int {
    let m = mutex(Full(4));
    l.with_lock(&m, |x: &mut Opt| -> Int {
        match &mut *x {
            Full(p) => { *x = Empty; *p },
            Empty => 0,
        }
    })
}
