// corpus.md §5.V R-generic-tracked-peer-own-region ❌ R-RegionRef, R-Spawn: R-generic-tracked-peer with every type naming the tracked arena: `main` makes it and lends it, so the callback's parameter is `Ref[t] PeerCell` and `T` is `Node[t]`, and `reg`'s generic `alloc_ref` still cannot show its glue reads no released peer
// Decision 12871 (review of decision 12709, which moved R-generic-tracked-peer's pin to `region-identity`). No type here names a region its storage is not in, so `region-identity` stays silent, and unchecked the run reaches what R-RegionRef is for: `Node`'s drop glue reads a peer already destroyed during the tracked release (object-liveness monitor).
//~ ERROR R-RegionRef @10
//~ ERROR R-Spawn @17
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct PeerCell: forget { peer: Ref[home] Leaf }
struct Node: destruct { cell: Ref[home] PeerCell } drop { event(self.cell.peer.name) }
fn reg<T, r: region>(t: &Tracked[r; Leaf, PeerCell, T], c: Ref[r] PeerCell, build: fn(Ref[r] PeerCell) -> T) -> Unit {
    let n = alloc_ref(t, build(c));
    ()
}
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let c = alloc_ref(t, PeerCell { peer: a });
    reg<Node[t]>(&t, c, |p: Ref[t] PeerCell| -> Node[t] { Node { cell: p } });
    let b = alloc_ref(t, Leaf { name: "b" });
    c.peer = b;
    destroy t
}
