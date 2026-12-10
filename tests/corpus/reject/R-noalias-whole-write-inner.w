// corpus.md §5.S.6 R-noalias-whole-write-inner ❌ R-Loan: an `&mut` of a struct's field handed beside a closure storing a new struct over the whole (decision 7973)
// A store over a struct writes each field it held in place (`held_access`, `whole_access`), the referent's included. Unchecked, `g` writes `s.v` through `a`, `f()` stores a new `P` over `s` through `b`, writing the old `v`: `noalias`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
struct P: forget { v: Int, w: Int }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
fn main() -> Int { let s = P { v: 0, w: 0 }; let a = &mut s.v; let b = &mut s; g(a, || -> Unit { *b = P { v: 2, w: 2 }; (*b).v = 3 }) }
