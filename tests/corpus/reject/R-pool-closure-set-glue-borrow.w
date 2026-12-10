// corpus.md §5.L.4 R-pool-closure-set-glue-borrow ❌ R-Escape
// As R-pool-closure-glue-borrow with `gen_set` of a handle into the captured pool (decision 298). Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @15
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("gdrop") }
struct S: destruct { r: &G } drop { let v = self.r.v; event("sdrop") }
fn main[al: Alloc, pn: Panic]() -> Int {
    let g0 = G { v: 0 };
    let g = G { v: 1 };
    let p = pool[al]();
    let h = gen_new(p, S { r: &g0 });
    let f = || -> Unit { let old = gen_set[pn](h, S { r: &g }); destroy old };
    f();
    destroy g;
    destroy p;
    destroy g0;
    0
}
