// corpus.md §5.T R-tracked-peer-enum-callback ❌ R-RegionRef
//~ ERROR R-RegionRef @8
struct Leaf: destruct { name: Str } drop { event("leaf") }
enum Cb: destruct { Run(fn() -> Unit), Keep(Leaf) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let _n = alloc_ref(t, Run(|| -> Unit { event(peer.name) }));
    destroy t
}
