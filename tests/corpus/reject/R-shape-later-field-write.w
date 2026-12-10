// corpus.md §5.T R-shape-later-field-write ❌ R-Loan
// A later field of a struct literal that changes a variant ends the payload borrow an earlier field holds.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct P: forget copy { a: &Int, b: Int }
fn main() -> Int {
    let e = Full(4);
    match &e {
        Full(p) => { let s = P { a: p, b: { e = Empty; 0 } }; *s.a },
        Empty => 0,
    }
}
