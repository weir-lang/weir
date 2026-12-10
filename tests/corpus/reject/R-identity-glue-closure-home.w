// corpus.md §5.D.1 R-identity-glue-closure-home ❌ W-Type: a closure written in drop glue, with a region binder of its own, binds `let g: Gen[home] Leaf` to a handle into another pool
// Decision 12877 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at the closure's `let`: a closure's `home` is its writer's, the glue's, even where its own `for<r: region>` gives it a scope of its own.
//~ ERROR W-Type @8
//~ UNCHECKED violation region-identity
struct Leaf: forget copy { v: Int }
struct N<T: forget>: destruct { t: Gen[home] Leaf, u: T } drop {
    let u = self.u;
    let f = for<r: region> |x: T| -> Int { let g: Gen[home] Leaf = x; 1 };
    let k = f(u);
    event("glue")
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let a = gen_new(p, Leaf { v: 1 });
    let b = gen_new(q, Leaf { v: 2 });
    let n = N<Gen[q] Leaf> { t: a, u: b };
    destroy n;
    destroy p;
    destroy q;
    0
}
