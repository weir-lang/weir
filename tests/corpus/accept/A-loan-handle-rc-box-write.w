// corpus.md §5.S.2 A-loan-handle-rc-box-write ✅ value 6: R-loan-handle-rc-write's neighbour, a write into a box the `Rc` payload holds beside its `&mut n`, under `w = &*h.r`
// `(*h.bx).x = 5` writes the box's storage, not what the stored `&mut n` points to, so the write ends no loan of `n` and `*w` reads 1 (decisions 6721, 6722; `handle_target`, deleted by decision 7770, followed only a borrow held past a handle, never a box). R-loan-handle-rc-box-write takes `&n` instead, which ends the stored `&mut n` (decision 7184).
//~ OUTCOME value 6
struct P: forget { x: Int }
struct SB: destruct { r: &mut Int, bx: Box[home] P }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 1;
    let h = rc[al](SB { r: &mut n, bx: new[al] P { x: 2 } });
    let w = &*h.r;
    (*h.bx).x = 5;
    let x = *w +% (*h.bx).x;
    destroy[fr] h;
    x
}
