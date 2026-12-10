// corpus.md §5.D R-tracked-peer-glue-holds ❌ R-RegionRef: R-tracked-peer-borrow-store whose glue never reads the borrow, refused all the same (decision 12630)
// Acceptance reads declared kinds and rows, never a glue body (`AGENTS.md` invariant 6): `Node` has glue and holds a borrow, so a store of a borrow of `t`'s storage into a value already in `t` is refused whatever the glue reads (R-RegionRef clause 3). The run is quiet.
//~ ERROR R-RegionRef @11
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop { event("node") }
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: &z });
    let b = alloc_ref(t, Leaf { d: 1u8 });
    n.peer = &*b;
    destroy t;
    destroy z
}
