// corpus.md §5.K.24 A-par-self-field-borrow-unnamed ✅ R-par-self-field-borrow-finally's neighbour: the branches name a fn, not `self`
// The branches of `par` name `one`, which resolves to no local or capability; only `self` shares what the fields borrow, so non-portable `a` stays on this thread (decision 344) (kills `src/check/builtins.rs:664:25: replace match guard x == "self" with true in Checker<'p>::check_par`). Value 0.
//~ OUTCOME value 0
struct A: forget affine { v: Int }
effect E { tail op get() -> Int; }
fn one() -> Int { 1 }
handler C[th: Threads](r: &Int) for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { let z = one(); () } }
}
fn main[th: Threads]() -> Int { let a = A { v: 1 }; with c = C[th](&a.v) { c.get() } }
