// corpus.md §5.K.3 R-tracked-peer-box ❌ R-RegionRef

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
// --- case ---
// droprow(Box[t] Notify) performs get⟨t⟩, because the boxed home-relative field names `t` itself.
//~ ERROR R-RegionRef @13
struct Notify: destruct { target: Ref[home] Leaf } drop { event(self.target.name) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = with t { new[t.alloc] Notify { target: a } };
    let m = alloc_ref(t, n);
    destroy t
}
//| struct Notify: destruct { target: Ref[home] Leaf } drop { event(self.target.name) }
//| let n = with t { new[t.alloc] Notify { target: a } }; let m = alloc_ref(t, n); destroy t
