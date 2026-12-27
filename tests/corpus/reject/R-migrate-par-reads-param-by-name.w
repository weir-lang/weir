// corpus.md §5.K.207 R-migrate-par-reads-param-by-name ❌ R-Migrate: a clause's `par` reads what its parameter borrows by another name
// What the branches reach of a parameter is asked of the perform's operand. (decision 16719).
//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op get(p: &Int) -> Int; }
handler C[th: Threads] for E shared cross { tail get(p: &Int) { let z = p; par[th] i in 0..2 { *z; }; 0 } }
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th] { c.get(&a.v) } }
