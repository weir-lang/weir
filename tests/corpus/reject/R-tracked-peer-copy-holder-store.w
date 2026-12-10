// corpus.md §5.D R-tracked-peer-copy-holder-store ❌ R-RegionRef: R-tracked-peer-borrow-store with the borrow inside a `copy` struct, `n.peer = Cp { r: &*b }` (decision 12630)
// What the stored value borrows is its origins, whatever holds the borrow (R-RegionRef clause 3). Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @15
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Cp: forget copy { r: &Leaf }
struct Node: destruct { peer: Cp } drop {
    if self.peer.r.d == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: Cp { r: &z } });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    n.peer = Cp { r: &*b };
    destroy t;
    destroy z
}
