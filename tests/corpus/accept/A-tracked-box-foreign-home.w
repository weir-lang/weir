// corpus.md §5.K.4 A-tracked-box-foreign-home ✅ R-RegionRef

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
// --- case ---
// The boxed `Notify`'s home is `t`, so its drop glue reads `t`, not peers in `u`.
//~ OUTCOME value ()
//~ TRACE a, leaf
struct Notify: destruct { target: Ref[home] Leaf } drop { event(self.target.name) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = with t { new[t.alloc] Notify { target: a } };
    let m = alloc_ref(u, n);
    destroy u;
    destroy t
}
//| let n = with t { new[t.alloc] Notify { target: a } }; let m = alloc_ref(u, n); destroy u; destroy t
