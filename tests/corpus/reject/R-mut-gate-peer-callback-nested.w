// corpus.md §5.K.196 R-mut-gate-peer-callback-nested ❌ R-RegionRef: R-tracked-peer-callback with the `CbNode` a field of a `Wrap` literal, and the payload of a `Some`: the outer literal keeps its field's stored callback's `get⟨t⟩` (hole 4570)
//~ ERROR R-RegionRef @10
//~ ERROR R-RegionRef @11
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct CbNode: destruct { on_drop: fn() -> Unit } drop { event("cbnode") }
struct Wrap: destruct { c: CbNode }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let n = alloc_ref(t, Wrap { c: CbNode { on_drop: || -> Unit { event(peer.name) } } });
    let m = alloc_ref(t, Some<CbNode>(CbNode { on_drop: || -> Unit { event(peer.name) } }));
    destroy t
}
