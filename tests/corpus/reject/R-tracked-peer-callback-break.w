// corpus.md §5.K.33 R-tracked-peer-callback-break ❌ R-RegionRef: a `break` value keeps its stored callback's `get⟨t⟩`
// (kills `src/check/expr.rs:1343:29: delete field value_gets from struct ExprInfo expression in Checker<'p>::check_loop`) as R-tracked-peer-callback, through a `loop`'s `break`.
//~ ERROR R-RegionRef @9
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct CbNode: destruct { on_drop: fn() -> Unit } drop { event("cbnode") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let n = alloc_ref(t, loop { break CbNode { on_drop: || -> Unit { event(peer.name) } } });
    destroy t
}
