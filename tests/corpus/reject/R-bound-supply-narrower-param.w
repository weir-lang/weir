// corpus.md §5.J R-bound-supply-narrower-param ❌ R-BoundSupply: the root `Alloc` supplied for an `f: Free` parameter of a callee within `names only {Free} ground {halt}` (decision 11384)
// The callee performs on `f` as a `Free` (R-Residual clause 1), which `B` admits, so the supplied capability's clause row `{heap, block, halt}` is held at the call (R-BoundSupply clause 7). Accepted at 0604ababd, which skipped the capability because `B` excludes its own atom, `Alloc`, though nothing charges `Alloc` in the callee.
//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
struct Q: forget copy { x: Int }
limit B = names only {Free} ground {halt};
fn rt[f: Free](q: Box[_] Q) -> Unit within B { destroy q }
fn main[al: Alloc]() -> Int { rt[al](new[al] Q { x: 1 }); 1 }
