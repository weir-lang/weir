// corpus.md §5.S.5 A-owned-cell-int-beside-borrow ✅ value 10: an `Int` field and a field inside the box are written in place through a second copy of an `Rc` while `s` borrows into the box (decision 7750)
// Neighbour of R-owned-cell-rc-box-replace: neither written place owns storage, so W-Type clause 21 lets both writes stand; `s` sees the new value (the §8.23 gap, by design).
//~ OUTCOME value 10
//~ TRACE
struct N: forget { k: Int }
struct P: forget { bx: Box[heap] N, w: Int }
fn main[al: Alloc]() -> Int {
    let x = rc[al](P { bx: new[al] N { k: 1 }, w: 2 });
    let y = rc_clone(&x);
    let s = &(*(*x).bx).k;
    let old = replace(&mut (*y).w, 5);
    (*(*y).bx).k = 3;
    let r = *s +% old +% (*x).w;
    destroy y;
    destroy x;
    r
}
