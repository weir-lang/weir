// corpus.md §5.T R-shape-write-via-closure ❌ R-Loan
// Calling a closure that writes the captured scrutinee ends its payload borrows.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(4);
    let f = || -> Unit { e = Empty };
    match &mut e {
        Full(p) => { f(); *p },
        Empty => 0,
    }
}
