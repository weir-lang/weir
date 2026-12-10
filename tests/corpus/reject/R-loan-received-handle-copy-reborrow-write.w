// corpus.md §5.S.2 R-loan-received-handle-copy-reborrow-write ❌ W-Type: A-loan-received-handle-copy-reborrow-write's neighbour, the parameter read through after the write through the reborrow `m = &mut *q` (decision 7336)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read `*(*x).r`: the entry loan `&*x` `m` held was walked and ended once the write's place was walked (`write_ends_walked`). Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-fn-copy-rbw-after.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let m = &mut *q;
    *m = 5;
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
