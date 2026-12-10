// corpus.md §5.S.5 R-owned-cell-inner-rc-replace ❌ W-Type: `replace` of an inner `Rc` holding the last copy of its cell, in an `Rc` payload, while `s` borrows into that cell (decision 7751)
// The owned kind is an `Rc` cell: `destroy old` drops its last copy and frees the cell `s` points into (`Owns::STORAGE` counts an `Rc`, which `needs_drop` alone would not for a `forget` payload). Unchecked, object-liveness reports the read.
//~ ERROR W-Type @10
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
struct P: destruct { inner: Rc[heap] N, w: Int }
fn main[al: Alloc]() -> Int {
    let x = rc[al](P { inner: rc[al](N { k: 1 }), w: 0 });
    let s = &(*(*x).inner).k;
    let old = replace(&mut (*x).inner, rc[al](N { k: 2 }));
    destroy old;
    let r = *s;
    destroy x;
    r
}
