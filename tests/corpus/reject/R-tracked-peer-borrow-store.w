// corpus.md §5.D R-tracked-peer-borrow-store ❌ R-RegionRef: `n.peer = &*b` hands a tracked value a borrow of a peer allocated after it, whose glue `destroy t` runs first (decision 12630)
// R-RegionRef clause 3: glue a tracked release runs reads no peer, through a handle or a borrow. Release runs `b`'s glue before `n`'s, which reads `b`. The base counted only reads through a handle (`get⟨t⟩`), and a borrow carries no region. Unchecked, object-liveness reports the read.
//~ ERROR R-RegionRef @14
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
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
