// corpus.md §5.K.6 R-borrow-shared-mut-field-write ❌ W-Type, R-Loan: writes behind an `&mut` read out of shared storage: a shared borrow freezes it
// Rejected since decision 644: `&W` freezes what it reaches, the `S` its `&mut` field points at included, so `w.m.n = v` and `let m = w.m` are W-Type (clause 15). Before: an `&mut` read out of `&W` was a copy, so `w.m.n = v` wrote the `S` it points at (decision 301). Since decision 7192 `r = &s.n` also ends `w.m`'s `&mut s`, which `set(&w, 2)` and `atomic_load(&w.a, …)` then use (R-Loan clause 14, both ways).
//~ ERROR W-Type @10
//~ ERROR W-Type @11
//~ ERROR W-Type @13
//~ ERROR R-Loan @22
struct S: forget { n: Int }
struct W: forget { m: &mut S, a: Atomic[Int] }
fn set(w: &W, v: Int) -> Unit {
    w.m.n = v;
    let m = w.m;
    m.n = m.n +% v;
    let q = &mut w.m.n;
    *q = *q +% 1;
    atomic_store(&w.a, v, Relaxed)
}
fn main() -> Int {
    let s = S { n: 0 };
    let w = W { m: &mut s, a: atomic(0) };
    let r = &w.m.n;
    r = &s.n;
    set(&w, 2);
    *r +% atomic_load(&w.a, Relaxed)
}
