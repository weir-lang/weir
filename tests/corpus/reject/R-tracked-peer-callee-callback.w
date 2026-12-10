// corpus.md §5.K.14 R-tracked-peer-callee-callback ❌ R-RegionRef

// A drop body passing a closure that reads a same-region peer to a not-yet-checked callee still performs get⟨home⟩ (R-RegionRef). (kills `src/check/driver.rs:44:17: delete match arm Ty::Fn(_, _, declared) in optimistic`; equivalent since decision 151, which redoes the ghost check once the callee is checked)
//~ ERROR R-RegionRef @11
struct Leaf: destruct { name: Str } drop { event("leaf") }
fn apply(g: fn() -> Unit) -> Unit { g() }
struct Node: destruct { peer: Ref[home] Leaf } drop { let p = self.peer; apply(|| -> Unit { event(p.name) }) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let leaf = alloc_ref(t, Leaf { name: "x" });
    let n = alloc_ref(t, Node { peer: leaf });
    destroy t
}
//| struct Leaf: destruct { name: Str } drop { event("leaf") }
//| fn apply(g: fn() -> Unit) -> Unit { g() }
//| struct Node: destruct { peer: Ref[home] Leaf } drop { let p = self.peer; apply(|| -> Unit { event(p.name) }) }
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let leaf = alloc_ref(t, Leaf { name: "x" });
//|     let n = alloc_ref(t, Node { peer: leaf });
//|     destroy t
//| }
