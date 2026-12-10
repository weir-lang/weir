// corpus.md §5.T R-shape-write-struct-field ❌ R-Loan
// A write to the struct field `s.e` ends the payload borrow taken by `match &mut s.e` on an owned local.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct S: forget copy { e: Opt }
fn main() -> Int {
    let s = S { e: Full(4) };
    match &mut s.e {
        Full(p) => { s.e = Empty; *p },
        Empty => 0,
    }
}
