// corpus.md §5.R.2 R-par-self-field-borrow-finally ❌ R-Migrate
// `C`'s `finally` shares `self` with the branches of `par`, which read `*self.r` on other threads. What the fields borrow is the caller's to check, as a parameter's referent is, but R-Par did not record it as held (`self_held`), so the `with` never checked that `a` is non-portable (decision 344). Migration monitor.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op get() -> Int; }
handler C[th: Threads](r: &Int) for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { let z = *self.r; () } }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th](&a.v) { c.get() } }
