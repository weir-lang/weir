// corpus.md §5.S.6 R-noalias-whole-read ❌ R-Loan: an `&mut` of a struct's field handed beside a closure copying the whole struct out, without storing to it (decision 7977)
// A read of a struct whole reads each field it holds in place (`held_access`, `inline_access`, `whole_access`), the referent's included. Unchecked, `g` writes `s.v` through `a`, `f()` copies `*b` out, reading the `v` it holds: `noalias`. Kills the `watching` guards of race.rs `inline_access` and `whole_access`, which no store reaches (decision 7977).
//~ ERROR R-Loan @7
//~ UNCHECKED violation noalias
struct P: forget copy { v: Int, w: Int }
fn g(a: &mut Int, f: fn() -> Int) -> Int { *a = 1; f() }
fn main() -> Int { let s = P { v: 0, w: 0 }; let a = &mut s.v; let b = &mut s; g(a, || -> Int { let q = *b; q.w }) }
