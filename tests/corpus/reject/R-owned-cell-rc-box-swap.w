// corpus.md §5.S.5 R-owned-cell-rc-box-swap ❌ W-Type: R-owned-cell-rc-box-replace with `swap`: the `Box` field of an `Rc` payload is swapped out through a second copy while `s` borrows into the box
// `swap` writes each operand in place as `replace` writes its one (W-Type clause 21): what shared-reached storage owns is immutable through it, so `swap(&mut (*y).bx, &mut nb)` is refused where `replace(&mut (*y).bx, nb)` is. Unchecked, `destroy nb` frees the box `s` points into and object-liveness reports the read. Neighbour: A-swap-locals-and-boxes.
//~ ERROR W-Type @12
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
struct P: forget { bx: Box[heap] N, w: Int }
fn main[al: Alloc]() -> Int {
    let x = rc[al](P { bx: new[al] N { k: 1 }, w: 0 });
    let y = rc_clone(&x);
    let s = &(*(*x).bx).k;
    let nb = new[al] N { k: 2 };
    swap(&mut (*y).bx, &mut nb);
    destroy nb;
    let r = *s;
    destroy y;
    destroy x;
    r
}
