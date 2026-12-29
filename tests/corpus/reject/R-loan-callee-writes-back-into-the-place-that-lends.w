// corpus.md §5.D.1 R-loan-callee-writes-back-into-the-place-that-lends ❌ R-Loan: `s.q` leads to `s.x`, and `poke` has `*v.q` and `v.x` as two places
//~ ERROR R-Loan @6
//~ UNCHECKED violation noalias
struct S: forget { x: Int, q: &mut Int }
fn poke(v: &mut S) -> Int { *v.q = 7; v.x }
fn main() -> Int { let z = 0; let s = S { x: 41, q: &mut z }; s.q = &mut s.x; poke(&mut s) }
