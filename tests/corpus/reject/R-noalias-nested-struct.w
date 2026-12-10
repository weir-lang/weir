// corpus.md §5.S.6 R-noalias-nested-struct ❌ R-Loan: an `&mut` of a struct holding another in place, handed beside a closure writing the inner one's field (decision 7973)
// The footprint follows objects held in place to any depth (`na_inline`): `s.p.v` is a field of the object `s.p` holds. Unchecked, `g` writes it through `a`, `f()` through `b`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
struct Q: forget { p: P, k: Int }
fn g(a: &mut Q, f: fn() -> Unit) -> Int { (*a).p.v = 1; f(); (*a).p.v }
fn main() -> Int { let s = Q { p: P { v: 0, w: 0 }, k: 0 }; let a = &mut s; let b = a; g(a, || -> Unit { (*b).p.v = 2 }) }
