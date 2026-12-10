// corpus.md §5.S.6 R-noalias-store-whole-cell ❌ R-Loan: an `&mut` of a struct's field handed beside a closure storing a new struct over the whole and writing the field (decision 7975)
// A store over a slot on the way to the referent changes what the referent holds: the footprint is computed again after the store (`na_stored`), never from the slot's old object. Unchecked, `f()` stores a new `P` in `s` and writes its `v` through `b`, and `g` reads `s.v` through `a`: `noalias`. Before decision 7975 the footprint was computed again at the old object's field accesses ahead of the store, kept the old object, and the run ended `value 3`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
fn main() -> Int { let s = P { v: 0, w: 0 }; let a = &mut s.v; let b = &mut s; g(a, || -> Unit { *b = P { v: 2, w: 2 }; (*b).v = 3 }) }
