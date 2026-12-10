// corpus.md §5.R.2 R-par-op-arg-borrow ❌ R-Migrate
// The clause of `get` shares its borrow argument `p` with the branches of `par`, which read `*p` on other threads. The argument's referent is the perform site's to check (`holds_args`), but R-Par did not record it as held, so `c.get(&a.v)` passed the non-portable `a` (decision 344). Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op get(p: &Int) -> Int; }
handler C[th: Threads] for E shared cross {
    tail get(p: &Int) { par[th] i in 0..2 { let z = *p; () }; 0 }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th] { c.get(&a.v) } }
