// corpus.md §5.S.2 A-loan-received-handle-copy-handed-read ✅ value 4: R-loan-received-handle-copy-handed-copy's neighbour, the closure only reads through a reborrow `q = &*(*x).r` of the payload's `&mut`
// The closure writes nothing, so handing it on ends no loan and the read through the parameter after is live. Value 4. Copying the `&mut` out, `q = (*x).r`, is W-Type since decision 7711.
//~ OUTCOME value 4
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = &*(*x).r; let t = *q; });
    *(*x).r +% *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
