// corpus.md §5.T R-shape-write-box-field ❌ R-Loan
// A write to a boxed struct's enum field ends the payload borrow taken through the box.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct S: forget { e: Opt }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] S { e: Full(4) };
    let v = match &mut b.e {
        Full(p) => { b.e = Empty; *p },
        Empty => 0,
    };
    destroy b;
    v
}
