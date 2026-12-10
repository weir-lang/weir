// corpus.md §5.D R-tracked-peer-glue-callee ❌ R-RegionRef: R-tracked-peer-borrow-store with the glue handing the borrow to a function that reads it (decision 12630)
// What the glue does with the borrow is in no row: the store is judged by what the value borrows (R-RegionRef clause 3). Unchecked, object-liveness reports the read in `look`.
//~ ERROR R-RegionRef @15
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
fn look(l: &Leaf) -> u8 { l.d }
struct Node: destruct { peer: &Leaf } drop {
    if look(self.peer) == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: &z });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    n.peer = &*b;
    destroy t;
    destroy z
}
