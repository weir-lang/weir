// corpus.md §5.D R-tracked-peer-borrow-at-alloc ❌ R-RegionRef: a tracked value made holding a borrow of a peer allocated before it, refused as a read through a handle to that peer is (decision 12630)
// R-RegionRef clause 3 holds whichever value is older, through a borrow as through a handle: the interpreter's release runs `Node`'s glue first and the run is quiet, but the clause depends on no allocation order (Kernel W's machine reports object-liveness on the `Int` twin, decision 12632).
//~ ERROR R-RegionRef @11
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = alloc_ref(t, Leaf { d: 1u8 });
    let n = alloc_ref(t, Node { peer: &*b });
    destroy t
}
