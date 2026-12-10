// corpus.md §5.S.6 R-noalias-store-whole-ref ❌ R-Loan, R-Spawn, W-Type: an `&mut` of a field of a struct inside a `Ref` payload handed beside a closure storing a new payload over the whole (decision 7975)
// A store over a payload whole (`replace_whole`) keeps the payload object and replaces the inner `P` it holds in place: the footprint is computed again after it. Unchecked, `f()` stores a new `Q` in `*x` and writes `p.v`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @10
//~ ERROR R-Spawn @10
//~ ERROR W-Type @10
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
struct Q: forget { p: P, k: Int }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
fn main[al: Alloc]() -> Int { let ar = arena[al](); let x = alloc_ref(ar, Q { p: P { v: 0, w: 0 }, k: 0 }); let r = g(&mut (*x).p.v, || -> Unit { *x = Q { p: P { v: 2, w: 2 }, k: 2 }; (*x).p.v = 3 }); destroy ar; r }
