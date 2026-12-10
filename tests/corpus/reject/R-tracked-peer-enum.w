// corpus.md §5.T R-tracked-peer-enum ❌ R-RegionRef
//~ ERROR R-RegionRef @12
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct PeerCell: forget { peer: Ref[home] Leaf }
struct Node: destruct { cell: Ref[home] PeerCell } drop { event(self.cell.peer.name) }
enum E: destruct { Full(Node), Empty }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let c = alloc_ref(t, PeerCell { peer: a });
    let n = alloc_ref(t, Full(Node { cell: c }));
    let b = alloc_ref(t, Leaf { name: "b" });
    c.peer = b;
    destroy t
}
