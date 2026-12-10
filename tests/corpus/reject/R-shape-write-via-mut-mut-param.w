// corpus.md §5.T R-shape-write-via-mut-mut-param ❌ R-Loan
// A callee handed `&mut r`, where `r` is `&mut e`, may change `e`'s variant through `**w`: `clr` assigns an enum behind two borrows, so it changes a shape behind `w`. The call writes behind the `&mut` in `r`, so it first ends the shared loan `&e` that `p` holds (R-Loan clause 21, decision 5375).
//~ ERROR R-Loan @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn clr(w: &mut &mut Opt) -> Unit { **w = Empty }
fn main() -> Int {
    let e = Full(4);
    let r = &mut e;
    match &e { Full(p) => { clr(&mut r); *p }, Empty => 0 }
}
