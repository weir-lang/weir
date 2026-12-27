// corpus.md §5.D.1 R-escape-self-reborrow-through-other ❌ R-Escape, R-Loan: `t.p = &j.w.x; j.p = t.p` ties `j` to its own `&mut` through a third place, so `uj(j)` may not take it whole (clause 4), and handing `j` on writes what it holds shared (decision 16739)
//~ ERROR R-Escape @8
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
struct J: forget { w: &mut P, p: &Int }
struct T: forget { q: &P, p: &Int }
fn f(t: T, j: J) -> Int { t.p = &j.w.x; j.p = t.p; uj(j) }
fn uj(j: J) -> Int { j.w.x = 5; *j.p }
fn main() -> Int { let a = P { x: 41, y: 0 }; let b = P { x: 1, y: 0 }; let z = 0; let y = 1; f(T { q: &b, p: &y }, J { w: &mut a, p: &z }) }
