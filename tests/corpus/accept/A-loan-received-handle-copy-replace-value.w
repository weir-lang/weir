// corpus.md §5.S.2 A-loan-received-handle-copy-replace-value ✅ value 4: R-loan-received-handle-copy-replace's neighbour, the closure `replace`s a copy of the value read through a reborrow `q = &*(*x).r` of the payload's `&mut`
// `replace(&mut c, 5)` writes the closure's own local `c`: nothing lands behind the `&mut`, so handing the closure on ends no loan and the read through the parameter after is live (decision 7330). Value 4. Copying the `&mut` out, `q = (*x).r`, is W-Type since decision 7711.
//~ OUTCOME value 4
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = &*(*x).r; let c = *q; let o = replace(&mut c, 5); });
    *(*x).r +% *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
