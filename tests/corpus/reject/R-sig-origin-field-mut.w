// corpus.md §5.D.1 R-sig-origin-field-mut ❌ R-Loan: `g(&v)`, declared `-> &{m.w} P`, lends what the `&mut` in that field points to: a reborrow through `v`, which `v.w.x = 5` ends (R-Escape clause 2; decision 16736)
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct M: forget { w: &mut P, k: Int }
fn g(m: &M) -> &{m.w} P { &*m.w }
fn f(v: M) -> Int { let r = g(&v); v.w.x = 5; r.x }
fn main() -> Int { let k = P { x: 1, y: 2 }; f(M { w: &mut k, k: 2 }) }
