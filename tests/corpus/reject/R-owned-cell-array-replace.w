// corpus.md §5.S.5 R-owned-cell-array-replace ❌ W-Type: `array_replace` of an element of an array of boxes in an `Rc` payload while `s` borrows into that element's box (decision 7751)
// The array owns its elements' boxes, so the operand's type owns storage; the built-in moves the element's box out under `s`. Unchecked, object-liveness reports the read.
//~ ERROR W-Type @11
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
struct P: forget { a: Array[2] Box[heap] N }
fn main[al: Alloc, p: Panic]() -> Int {
    let x = rc[al](P { a: [new[al] N { k: 1 }, new[al] N { k: 3 }] });
    let e = array_ref[p](&(*x).a, 0usize);
    let s = &(**e).k;
    let old = array_replace[p](&mut (*x).a, 0usize, new[al] N { k: 2 });
    destroy old;
    let r = *s;
    destroy x;
    r
}
