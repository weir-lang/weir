// corpus.md §5.D.1 R-identity-budget-region-free-fields ❌ W-Type: an `S<Q<R>>` literal whose `b: Box[heap] P` field is an arena box, after a field holding 64 copies of a region-free `Q<R>`
// Decision 12877 (mutants of the review's diff survived without it). Unchecked, `region-identity` fires at the literal: a walk spends its 64 objects only on fields whose type names a region (`names_region_in`), so the 64 elements beside cost nothing and `b` is reached.
//~ ERROR W-Type @12
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct R: forget copy { v: Int }
struct Q<U: forget copy>: forget copy { r: U }
struct S<T: forget copy>: destruct { qs: Array[64] T, b: Box[heap] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        let s = S<Q<R>> { qs: array_repeat(Q<R> { r: R { v: 1 } }, 64usize), b: new[a.alloc] P { x: 1 } };
        let n = s.b.x;
        destroy s;
        n
    };
    destroy a;
    n
}
