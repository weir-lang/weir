// corpus.md §5.R.2 A-par-op-arg-borrow-portable ✅ R-par-op-arg-borrow with `A` portable (decision 344)
// Default path: value 0.
//~ OUTCOME value 0
struct A: forget { v: Int }
effect E { tail op get(p: &Int) -> Int; }
handler C[th: Threads] for E shared cross {
    tail get(p: &Int) { par[th] i in 0..2 { let z = *p; () }; 0 }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th] { c.get(&a.v) } }
