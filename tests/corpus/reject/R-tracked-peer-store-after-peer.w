// corpus.md §5.D R-tracked-peer-store-after-peer ❌ R-RegionRef: R-tracked-peer-borrow-store with the peer allocated first, refused all the same (decision 12630)
// R-RegionRef clause 3 depends on no allocation order, as for a read through a handle (R-tracked-peer-borrow-at-alloc). The run is quiet.
//~ ERROR R-RegionRef @13
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let t = tracked_arena[al]();
    let b = alloc_ref(t, Leaf { d: 1u8 });
    let n = alloc_ref(t, Node { peer: &z });
    n.peer = &*b;
    destroy t;
    destroy z
}
