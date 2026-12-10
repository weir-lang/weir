// corpus.md §5.T R-shape-later-argument-write ❌ R-Loan
// A later argument that changes a variant ends the payload borrow an earlier argument holds.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn first(p: &Int, n: Int) -> Int { *p +% n }
fn main() -> Int {
    let e = Full(4);
    match &e {
        Full(p) => first(p, { e = Empty; 0 }),
        Empty => 0,
    }
}
