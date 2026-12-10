// corpus.md §5.D A-tracked-peer-borrow-no-glue ✅ trace one, leaf: a tracked value with no glue made holding a borrow of a peer, read before `destroy t` (decision 12630)
// R-RegionRef clause 3 refuses a borrow of `t`'s storage only where the release may read it (clause 5's case): releasing `W` runs no code, so nothing reads `b` there.
//~ TRACE one, leaf
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct W: forget { p: &Leaf }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = alloc_ref(t, Leaf { d: 1u8 });
    let w = alloc_ref(t, W { p: &*b });
    if w.p.d == 1u8 { event("one") } else { event("other") };
    destroy t
}
