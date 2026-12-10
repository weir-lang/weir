// corpus.md §5.T R-shape-loop-back-edge ❌ R-Loan
// A payload borrow kept across a loop's back edge ends at a write in the earlier iteration.
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(7);
    let d = 0;
    let q = &d;
    let i = 0;
    loop {
        if i == 1 { break *q } else { () };
        match &e { Full(p) => q = p, Empty => () };
        e = Empty;
        i = i +% 1
    }
}
