// corpus.md §5.T R-shape-write-through-param ❌ R-Loan
// R-ShapeStable × R-Escape: writing the whole enum through `*x` ends the payload borrow taken by `match &mut *x`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn f(x: &mut Opt) -> Int {
    match &mut *x {
        Full(p) => { *x = Empty; *p },
        Empty => 0,
    }
}
fn main() -> Int {
    let e = Full(4);
    f(&mut e)
}
