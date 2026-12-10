// corpus.md §5.S.2 A-loan-received-handle-copy-read ✅ value 4: R-loan-received-handle-copy-write's neighbour, the payload's `&mut` reborrowed `q = &*(*x).r` and only read
// Reading through the reborrow ends nothing: the entry loan of `*x` is live at the read through the parameter. Value 4. A copy `q = (*x).r` of the `&mut` out of the handle's payload is W-Type since decision 7711 (R-handle-mut-loan-received-handle-copy-write-unobserved); a reader reborrows it `&*`.
//~ OUTCOME value 4
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Int {
    let q = &*(*x).r;
    let t = *q;
    t +% *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
