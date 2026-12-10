// corpus.md §5.K.203 R-project-temporary-box-of-pointer ❌ W-Type clause 6: a field read out of a temporary box holding a borrow, an `Rc`, an `Arc` or a `Ref` dereferences that pointer through no place, as out of the bare pointer (hole, decision 6630)
// Each projection reads `x` through the box and then the pointer it holds, as `(**t).x`: only a place is dereferenced (W-Type clause 6), so each binds the box first. Before, a temporary's projection checked only its outermost type, accepted all four, and the run ended ill-formed.
//~ ERROR W-Type @11
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR W-Type @15
//~ UNCHECKED ill-formed
struct G: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let g = G { x: 7 };
    let a = (new[al] (&g)).x;
    let b = (new[al] (rc[al](G { x: 1 }))).x;
    let c = (new[al] (arc[al](G { x: 2 }))).x;
    let ar = arena[al]();
    let d = (new[al] (alloc_ref(ar, G { x: 3 }))).x;
    destroy ar;
    a +% b +% c +% d
}
