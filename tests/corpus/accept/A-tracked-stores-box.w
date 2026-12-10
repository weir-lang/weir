// corpus.md §5.O.3 A-tracked-stores-box ✅ R-RegionRef

// A tracked region destroys what it stores at release, so it may hold a box of a `forget` type: `destroy t` frees it before `a` is released (value 1).
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let t = tracked_arena[al]();
    let r = with a { alloc_ref(t, new[a.alloc] P { x: 1 }) };
    let v = r.x;
    destroy t;
    v
}
