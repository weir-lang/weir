// corpus.md §5.J R-bound-edge-abort ❌ R-Bound: a function within `edges {}` raises to the root `Throw`
// The raise unwinds the limited call to a handler made outside it: edge `A` of its extent, which `edges {}` lacks. The checker blames the capability's kind (R-Residual's edge clause, decision 120's inference): `t` must be one whose `throw` takes no `A` edge, and the root `Throw` supplied at `main`'s call is not (R-Bound). Unchecked, `effect-row` observes the edge where the unwind starts (`M::abort`, `row_edge`) and fires (core.md §8.22).
//~ ERROR R-Bound @6
//~ UNCHECKED violation effect-row
fn f[t: Throw]() -> Int within edges {} { t.throw("x") }
fn main[t: Throw]() -> Int { f[t]() }
