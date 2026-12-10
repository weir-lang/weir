// corpus.md §5.R.2 A-par-self-field-borrow-portable ✅ R-par-self-field-borrow-finally with `A` portable (decision 344)
// Default path: value 0.
//~ OUTCOME value 0
struct A: forget { v: Int }
effect E { tail op get() -> Int; }
handler C[th: Threads](r: &Int) for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { let z = *self.r; () } }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th](&a.v) { c.get() } }
