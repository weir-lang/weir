// corpus.md §5.H.2 R-tracked-peer-option ❌ R-RegionRef(tracked: `get⟨t⟩ ∈ droprow`)

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
// --- case ---
// get⟨home⟩ ∈ droprow(Node). Release runs in reverse registration order, so `b` dies first.
//~ ERROR R-RegionRef @13
//~ UNCHECKED violation object-liveness
struct Node: destruct { peer: Ref[home] Leaf } drop { event(self.peer.name) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = alloc_ref(t, Node { peer: a });
    let b = alloc_ref(t, Leaf { name: "b" });
    n.peer = b;
    destroy t
}
//| struct Node { peer: Option<Ref[t] Node>, log: LogHandle }
//| impl Drop for Node { fn drop(&own self) { if let Some(p) = self.peer { p.log.write("bye") } } }
//| t.alloc_ref(Node { … });
