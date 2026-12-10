// corpus.md §5.O.3 R-tracked-peer-helper ❌ R-RegionRef

// Drop glue that hands a `Ref[home]` to a function that dereferences it performs `get⟨home⟩` through the callee: `InstSummary.gets` exports the body's `get` atoms in the signature's regions (`_` and owner parameters), and a call instantiates them as it does the parameter types and adds them, as a perform does (decision 85). The muted `drop_body_gets` reads the atoms of every checked instance of the callee (memoized in `drop_gets`) and is recomputed when they grow (§8.2). Object-liveness monitor. `rd` performs `get⟨_⟩`; called from `Notify`'s glue with a `Ref[home]`, the call adds `get⟨home⟩` (R-RegionRef).
//~ ERROR R-RegionRef @12
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
fn rd(x: Ref[_] Leaf) -> Unit { event(x.name) }
struct Notify: destruct { target: Ref[home] Leaf } drop { rd(self.target) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = alloc_ref(t, Notify { target: a });
    let b = alloc_ref(t, Leaf { name: "b" });
    n.target = b;
    destroy t
}
//| struct Leaf: destruct { name: Str } drop { event("leaf") }
//| fn rd(x: Ref[_] Leaf) -> Unit { event(x.name) }
//| struct Notify: destruct { target: Ref[home] Leaf } drop { rd(self.target) }
//| fn main() -> Unit {
//|     let t = tracked_arena();
//|     let a = alloc_ref(t, Leaf { name: "a" });
//|     let n = alloc_ref(t, Notify { target: a });
//|     let b = alloc_ref(t, Leaf { name: "b" });
//|     n.target = b;
//|     destroy t
//| }
