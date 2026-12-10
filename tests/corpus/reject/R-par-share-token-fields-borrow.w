// corpus.md §5.R.2 R-par-share-token-fields-borrow ❌ R-Par
// The branches of `par` share `g`, a portable token by its signature whose instance's fields borrow the non-portable `a`; each branch's `g.x()` reads it on its own thread. R-Par judged shared tokens by their signatures only (decision 344, R-ShareCap clause 3). Migration monitor.
//~ ERROR R-Par @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect E { tail op get() -> Int; }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { let a = A { v: 1 }; with g = G(&a.v) { par[th] i in 0..2 { g.x(); () } } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
