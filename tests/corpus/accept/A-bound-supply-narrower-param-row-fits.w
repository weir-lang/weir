// corpus.md §5.J A-bound-supply-narrower-param-row-fits ✅ R-BoundSupply: R-bound-supply-narrower-param with `B`'s ground admitting the root `Alloc`'s clause row (decision 11384; value 1)
// The supplied capability is held by its clause row where `B` admits the atom the callee charges it as, `Free`; its own atom, `Alloc`, is not charged, so `names only {Free}` stays.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
limit B = names only {Free} ground {heap, block, halt};
fn rt[f: Free](q: Box[_] Q) -> Unit within B { destroy q }
fn main[al: Alloc]() -> Int { rt[al](new[al] Q { x: 1 }); 1 }
