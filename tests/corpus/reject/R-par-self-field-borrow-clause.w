// corpus.md §5.R.2 R-par-self-field-borrow-clause ❌ R-Migrate
// R-par-self-field-borrow-finally with the `par` in the clause `c.get()` runs (decision 344). Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op get() -> Int; }
handler C[th: Threads](r: &Int) for E shared cross {
    tail get() { par[th] i in 0..2 { let z = *self.r; () }; 0 }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th](&a.v) { c.get() } }
