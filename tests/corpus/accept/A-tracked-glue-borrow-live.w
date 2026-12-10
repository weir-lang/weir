// corpus.md §5.L.4 A-tracked-glue-borrow-live ✅ R-Escape

// As R-tracked-glue-borrow with `g` destroyed after `t`. `s`'s glue reads `g`, which is destroyed after `t` releases it.
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[al]();
    let s = alloc_ref(t, S { r: &g });
    destroy t;
    destroy g;
    0
}
