// corpus.md §5.S.6 R-noalias-struct-referent ❌ R-Loan: an `&mut` of a struct handed beside a closure writing one of its fields through a copy (decision 7973)
// `a`'s referent `s` holds its fields in place, so a field is a location of the footprint as an object it holds (`Foot::objs`), not as a slot. Unchecked, `g` writes `s.v` through `a`, `f()` writes it through `b`, `g` reads it through `a`: `noalias`. Kills `Foot::holds`' object guard, `na_access`'s object key and `na_held`/`na_inline` (decision 7973).
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
fn g(a: &mut P, f: fn() -> Unit) -> Int { (*a).v = 1; f(); (*a).v }
fn main() -> Int { let s = P { v: 0, w: 0 }; let a = &mut s; let b = a; g(a, || -> Unit { (*b).v = 2 }) }
