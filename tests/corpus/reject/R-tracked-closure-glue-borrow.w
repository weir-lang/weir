// corpus.md §5.L.4 R-tracked-closure-glue-borrow ❌ R-Escape
// As R-tracked-child-glue-borrow with a closure called in place (decision 298). Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[al]();
    let f = || -> Unit { let s = alloc_ref(t, S { r: &g }); };
    f();
    destroy g;
    destroy t;
    0
}
