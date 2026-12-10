// corpus.md §5.L.4 A-tracked-closure-own-region-borrow ✅ A closure stores a borrow of its capture into a tracked region it owns
// `t` is the closure's own local, so it may depend on the captured `g`: it is released before the closure returns (decision 298).
//~ OUTCOME value 0
//~ TRACE sdrop, gdrop
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let f = || -> Unit {
        let t = tracked_arena[al]();
        let s = alloc_ref(t, S { r: &g });
        destroy t
    };
    f();
    destroy g;
    0
}
