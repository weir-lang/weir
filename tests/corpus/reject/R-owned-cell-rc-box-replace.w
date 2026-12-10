// corpus.md §5.S.5 R-owned-cell-rc-box-replace ❌ W-Type: `replace` of a `Box` field in an `Rc` payload through a second copy while `s` borrows into the box (WriteHunt2 finding 1, decision 7751)
// The witness of the class: `s` points into the box `x`'s payload owns; `replace(&mut (*y).bx, …)` moves that box out through another copy of the handle and `destroy old` frees it, and nothing ties `s` to the box. W-Type clause 21 refuses the write: what shared-reached storage owns is immutable through it (decision 7750). Unchecked, object-liveness reports the read. Neighbours: A-owned-cell-int-beside-borrow, A-owned-cell-borrow-read, A-owned-cell-mutex.
//~ ERROR W-Type @11
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
struct P: forget { bx: Box[heap] N, w: Int }
fn main[al: Alloc]() -> Int {
    let x = rc[al](P { bx: new[al] N { k: 1 }, w: 0 });
    let y = rc_clone(&x);
    let s = &(*(*x).bx).k;
    let old = replace(&mut (*y).bx, new[al] N { k: 2 });
    destroy old;
    let r = *s;
    destroy y;
    destroy x;
    r
}
