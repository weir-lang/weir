// corpus.md §5.R.2 A-par-share-token-fields-borrow-portable ✅ R-par-share-token-fields-borrow with `A` portable (decision 344)
// Default path: value 0.
//~ OUTCOME value 0
struct A: forget { v: Int }
effect E { tail op get() -> Int; }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { let a = A { v: 1 }; with g = G(&a.v) { par[th] i in 0..2 { g.x(); () } } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
