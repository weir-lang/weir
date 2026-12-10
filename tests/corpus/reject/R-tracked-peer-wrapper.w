// corpus.md §5.H.2 R-tracked-peer-wrapper ❌ R-RegionRef

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
// --- case ---
// The field's own destructor dereferences the peer. `Node2` has no user destructor; the field's destructor dereferences the peer.
//~ ERROR R-RegionRef @13
struct Notify: destruct { target: Ref[home] Leaf } drop { event(self.target.name) }
struct Node2: destruct { n: Notify }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = alloc_ref(t, Node2 { n: Notify { target: a } });
    destroy t
}
//| struct Notify { target: Ref[t] Node }
//| impl Drop for Notify { fn drop(&own self) { self.target.log.write("gone") } }
//| struct Node { n: Notify }                                  // Node has no user destructor
//| t.alloc_ref(Node { … });
