// corpus.md §5.D R-tracked-peer-field-borrow-store ❌ R-RegionRef: R-tracked-peer-borrow-store with a borrow of the younger peer's `Int` field, read by the glue through `*self.peer` (decision 12630)
// The borrow `&(*b).d` reaches `b`'s storage in `t` as `&*b` does (R-RegionRef clause 3). Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @14
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &u8 } drop {
    if *self.peer == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = 7u8;
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: &z });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    n.peer = &(*b).d;
    destroy t
}
