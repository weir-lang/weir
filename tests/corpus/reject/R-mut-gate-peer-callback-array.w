// corpus.md §5.K.196 R-mut-gate-peer-callback-array ❌ R-RegionRef: R-tracked-peer-callback with the `CbNode` inside an array literal: the array keeps its element's stored callback's `get⟨t⟩` (hole 4570)
// (kills `src/check/expr.rs:1369:13: delete field value_gets from struct ExprInfo expression in Checker<'p>::check_array_lit`, as of b3dd1345, under which, as on the unfixed checker, the array was allocated in `t`)
//~ ERROR R-RegionRef @9
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct CbNode: destruct { on_drop: fn() -> Unit } drop { event("cbnode") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let n = alloc_ref(t, [CbNode { on_drop: || -> Unit { event(peer.name) } }]);
    destroy t
}
