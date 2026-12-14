// corpus.md §5.V R-generic-tracked-peer ❌ R-Home, R-RegionRef, R-Spawn
// A tracked `alloc_ref(t, v: T)` cannot show `get⟨t⟩ ∉ droprow(T)` for an abstract `T` (`dr.params` is non-empty), so it is rejected (R-RegionRef). Unchecked, `Node`'s drop glue reads a peer already destroyed during tracked release (object-liveness monitor). Since decision 377 `build(c)` is also R-Home: `c` is in the local `t`, while `build`'s `_` is `reg`'s ambient region at entry.
//~ ERROR R-Home @14
//~ ERROR R-RegionRef @14
//~ ERROR R-Spawn @20
//~ UNCHECKED violation region-identity
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct PeerCell: forget { peer: Ref[home] Leaf }
struct Node: destruct { cell: Ref[home] PeerCell } drop { event(self.cell.peer.name) }
fn reg<T>[al: Alloc](build: fn(Ref[_] PeerCell) -> T) -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let c = alloc_ref(t, PeerCell { peer: a });
    let r = alloc_ref(t, build(c));
    let b = alloc_ref(t, Leaf { name: "b" });
    c.peer = b;
    destroy t
}
fn main[al: Alloc]() -> Unit {
    reg<Node>[al](|p: Ref[_] PeerCell| -> Node { Node { cell: p } })
}
// Decision 12709: unchecked, region-identity fires first, at the closure parameter typed in `heap` handed a `Ref` into the tracked region (R-Home's half of the case); the object-liveness read the header describes follows it.
