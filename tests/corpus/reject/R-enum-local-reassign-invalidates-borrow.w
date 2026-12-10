// corpus.md §5.T R-enum-local-reassign-invalidates-borrow ❌ R-Loan
//~ ERROR R-Loan @8
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(5);
    match &e {
        Full(p) => { e = Empty; *p },
        Empty => 0,
    }
}
