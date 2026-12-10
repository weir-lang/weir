// corpus.md §5.D.1 R-identity-glue-home-let ❌ W-Type: drop glue binds `let r: Gen[home] Leaf` to its `T` field, a handle into another pool than the one its `home` field is in
// Decision 12877 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at the `let`: in glue `home` is the region read off the value (`home_of`, here `t`'s pool), and `self.u` lies in `q`.
//~ ERROR W-Type @6
//~ UNCHECKED violation region-identity
struct Leaf: forget copy { v: Int }
struct N<T: forget>: destruct { t: Gen[home] Leaf, u: T } drop { let r: Gen[home] Leaf = self.u; event("glue") }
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
