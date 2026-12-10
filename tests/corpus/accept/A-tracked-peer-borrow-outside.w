// corpus.md §5.D A-tracked-peer-borrow-outside ✅ trace one, one, leaf, leaf, leaf: tracked values handed, through their handles, borrows of a local and of a value of another tracked region, each destroyed after `t` (decision 12630)
// Storage outside `t` outlives `t`'s release by `t`'s dependency on what its values' glue borrows (R-RegionRef clause 5, R-Escape), so R-RegionRef clause 3 refuses only a borrow of `t`'s own storage.
//~ TRACE one, one, leaf, leaf, leaf
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: &Leaf } drop {
    if self.peer.d == 1u8 { event("one") } else { event("other") }
}
fn main[al: Alloc]() -> Unit {
    let z = Leaf { d: 7u8 };
    let y = Leaf { d: 1u8 };
    let u = tracked_arena[al]();
    let t = tracked_arena[al]();
    let n = alloc_ref(t, Node { peer: &z });
    let m = alloc_ref(t, Node { peer: &z });
    let b = alloc_ref(u, Leaf { d: 1u8 });
    n.peer = &y;
    m.peer = &*b;
    destroy t;
    destroy u;
    destroy y;
    destroy z
}
