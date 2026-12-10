// corpus.md §5.T R-shape-write-via-box-param ❌ R-Loan
// A callee handed `&mut b`, where `b` is a box of a struct holding an enum, may change the enum's variant: `clr` assigns `b.e`, an enum behind the box, so it changes a shape behind `b`. Its footprint `{e}` covers the payload loan `p` holds (`*.e`), so the call ends that loan, as it does unboxed: R-Loan at `*p`, where R-Escape reported the shape change before decision 3910.
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct S: forget { e: Opt }
fn clr(b: &mut Box[_] S) -> Unit { b.e = Empty }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] S { e: Full(4) };
    let v = match &b.e { Full(p) => { clr(&mut b); *p }, Empty => 0 };
    destroy b;
    v
}
