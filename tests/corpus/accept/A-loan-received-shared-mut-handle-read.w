// corpus.md §5.S.2 A-loan-received-shared-mut-handle-read ✅ value 0: R-loan-received-shared-mut-handle's neighbour, the `&mut` the handle's payload holds reborrowed `&*` and only read, then read through the parameter
// The parameter's entry loan (R-Loan clause 11) now stands for what `& &mut Rc[heap] S2` freezes; a shared reborrow only read ends no loan, so the read through the parameter after is accepted. Before decision 7711 `q` was a copy `(***x).r`, the precision guard of hole 7317's fix; copying an `&mut` out of a handle's payload is W-Type now. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn f(x: & &mut Rc[heap] S2) -> Int {
    let q = &*(***x).r;
    let t = *q;
    *(***x).r +% t
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let m = &mut b;
    let v = f(&m);
    destroy b;
    v
}
