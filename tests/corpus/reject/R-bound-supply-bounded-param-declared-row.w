// corpus.md §5.J R-bound-supply-bounded-param-declared-row ❌ R-BoundSupply: R-bound-supply-bounded-param-row with `mk`'s row declared, `[a: Alloc row {halt}]` (decision 10901)
// The declared row is a component of `a`'s bound as an inferred one is, and was dropped at the call of a limited function the same way (without `within soft` on `mk` it is R-Bound's). The root `Alloc`'s `{heap, block}` is outside `{halt}`. Unchecked, `effect-row` fires at the allocation inside `rt`.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
struct Q: forget copy { x: Int }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within realtime { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc row {halt}]() -> Unit within soft { rt[a]() }
fn main[al: Alloc]() -> Int {
    mk[al]();
    1
}
