// corpus.md §5.D R-unbox-shared-reached ❌ W-Move

// A box an `Rc` cell holds is shared-reached: `*c` reads it out of the cell, which only a copy may (W-Move). Unchecked, the other handle `d` then reads through a box already released (object-liveness monitor).
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](new[al] P { x: 1 });
    let d = rc_clone(&c);
    let p = unbox(*c);
    destroy c;
    let y = (**d).x;
    destroy d;
    p.x +% y
}
