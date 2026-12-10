// corpus.md §5.T R-shape-write-via-borrowed-struct-mut ❌ R-Loan
// A callee handed `&mut w`, where `w` holds `&mut e`, may write `e` through `w.o`: `clr` assigns an enum in storage its parameter's referent reaches, so it changes a shape behind `w` (R-Footprint clause 4), whatever the path to it. The call writes behind the `&mut` in `w`, so it first ends the shared loan `&e` that `p` holds (R-Loan clause 21, decision 5375); the shape's R-Escape stands behind it.
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt }
fn clr(w: &mut W) -> Unit { *w.o = Empty }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e };
    match &e { Full(p) => { clr(&mut w); *p }, Empty => 0 }
}
//| struct W: forget copy { o: &mut Opt }
//| fn clr(w: &mut W) -> Unit { *w.o = Empty }
//| match &e { Full(p) => { clr(&mut w); *p }, Empty => 0 }
