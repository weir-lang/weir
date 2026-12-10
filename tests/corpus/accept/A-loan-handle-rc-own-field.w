// corpus.md §5.S.2 A-loan-handle-rc-own-field ✅ value 6: R-loan-handle-rc-holder's neighbour, a write of the `Rc` payload's own field under `w = &b`
// `b.x = 5` writes the `Rc`'s region storage, not what the stored `&mut n` points to, so it ends no loan of `b` and `(*w).x` reads 5 (decision 6581).
//~ OUTCOME value 6
struct S2: forget { x: Int, r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let b = rc[al](S2 { x: 2, r: &mut n });
    let w = &b;
    b.x = 5;
    let x = (*w).x;
    destroy b;
    x +% n
}
