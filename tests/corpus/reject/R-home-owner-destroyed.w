// corpus.md §5.K.5 R-home-owner-destroyed ❌ R-Escape

// `n: Notify[t]` is destroyed after `t`, and its glue reads `target` (object-liveness monitor).
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct Notify: destruct { target: Ref[home] Leaf } drop { event(self.target.name) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let a = alloc_ref(t, Leaf { name: "a" });
    let n = Notify { target: a };
    destroy t;
    destroy n
}
//| let n = Notify { target: a }; destroy t; destroy n
