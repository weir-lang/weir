// corpus.md §5.L.4 R-pool-closure-glue-borrow ❌ R-Escape
// As R-tracked-closure-glue-borrow with `gen_new` into a captured pool, whose release runs `S`'s glue too (decision 298). Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let p = pool[al]();
    let f = || -> Unit { let s = gen_new(p, S { r: &g }); };
    f();
    destroy g;
    destroy p;
    0
}
