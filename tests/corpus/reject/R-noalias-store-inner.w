// corpus.md §5.S.6 R-noalias-store-inner ❌ R-Loan: an `&mut` of a struct handed beside a closure storing a new struct over a field it holds in place and writing into it (decision 7975)
// A store over a slot the referent holds in place (`Foot::objs`, not a slot on the walk's way) changes the objects it holds: the footprint is computed again after the store (`na_stored`). Unchecked, `f()` stores a new `P` in `s.p` through `b` and writes its `v`, and `g` reads it through `a`: `noalias`. Before decision 7975 the footprint kept the old `P` and the run ended `value 3`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
struct Q: forget { p: P, k: Int }
fn g(a: &mut Q, f: fn() -> Unit) -> Int { f(); (*a).p.v }
fn main() -> Int { let s = Q { p: P { v: 0, w: 0 }, k: 0 }; let a = &mut s; let b = a; g(a, || -> Unit { (*b).p = P { v: 2, w: 2 }; (*b).p.v = 3 }) }
