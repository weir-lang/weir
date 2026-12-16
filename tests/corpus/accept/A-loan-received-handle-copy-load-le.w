// corpus.md §5.S.2 A-loan-received-handle-copy-load-le ✅ value 2: R-loan-received-handle-copy-store-le's neighbour, the closure only loads through a reborrow `q = &*(*x).r` of the payload's `&mut`
// `load_le<u32>(q, 0)` takes a shared borrow, which writes nothing: handing the closure on ends no loan and the load through the parameter after is live (decision 7330). Value 2. Copying the `&mut` out, `q = (*x).r`, is W-Type since decision 7711.
//~ OUTCOME value 2
struct S2: forget { r: &mut Array[8] u8 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = &*(*x).r; let t = load_le<u32>(array_view(q), 0); });
    let w = load_le<u32>(array_view(&*(*x).r), 0);
    2
}
fn main[al: Alloc]() -> Int {
    let n = array_repeat(0u8, 8);
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
