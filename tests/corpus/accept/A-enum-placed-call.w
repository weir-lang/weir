// corpus.md §5.T A-enum-placed-call ✅ `alloc_ref(t, Full(Leaf { name: "a" }))` places a payload variant literal in `t`
//~ OUTCOME value ()
//~ TRACE leaf
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct Peer: forget { to: Ref[home] Leaf }
enum E: destruct { Full(Peer), Empty }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let _e = alloc_ref(t, Full(Peer { to: a }));
    destroy t
}
