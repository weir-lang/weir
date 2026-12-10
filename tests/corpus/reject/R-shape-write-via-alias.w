// corpus.md §5.T R-shape-write-via-alias ❌ R-Loan
// A write through an `&mut` alias of the scrutinee ends its payload borrows.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(4);
    let o = &mut e;
    match &mut *o {
        Full(p) => { let q = &mut e; *q = Empty; *p },
        Empty => 0,
    }
}
