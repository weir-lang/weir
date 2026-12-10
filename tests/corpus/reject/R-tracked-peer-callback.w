// corpus.md §5.H.2 R-tracked-peer-callback ❌ R-RegionRef (the capture set of the stored callback carries `get⟨t⟩`)

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
// --- case ---
// The capture set of the stored callback carries get⟨t⟩, called or not (M0 cannot call a stored callback: W-FnValue).
//~ ERROR R-RegionRef @12
struct CbNode: destruct { on_drop: fn() -> Unit } drop { event("cbnode") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let peer = alloc_ref(t, Leaf { name: "x" });
    let n = alloc_ref(t, CbNode { on_drop: || -> Unit { event(peer.name) } });
    destroy t
}
//| struct Node { on_drop: Box<dyn Fn()> }
//| impl Drop for Node { fn drop(&own self) { (self.on_drop)() } }
//| let peer: Ref[t] Node = …;
//| t.alloc_ref(Node { on_drop: Box::new(move || peer.log.write("x")) });
