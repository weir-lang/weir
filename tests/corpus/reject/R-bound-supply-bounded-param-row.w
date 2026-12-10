// corpus.md §5.J R-bound-supply-bounded-param-row ❌ R-BoundSupply: a function within `soft` hands its `Alloc` parameter to a `realtime` callee, and `main` supplies the root `Alloc`, whose `heap` `soft` admits and `realtime` excludes (decision 10901)
// `rt[a]()` narrows `mk`'s `a` to the row `realtime` admits within `soft` (R-Bound inference: `weir interface` shows `row {halt, Alloc, Free}`). A call of a limited function compared only the limit, never its parameters' rows, so the root's `{heap, block, halt}` passed. Now R-BoundSupply holds each supplied capability to the row its parameter's published bound holds as well, declared or inferred. Unchecked, `effect-row` fires at the allocation inside `rt`.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
struct Q: forget copy { x: Int }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within realtime { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc]() -> Unit within soft { rt[a]() }
fn main[al: Alloc]() -> Int {
    mk[al]();
    1
}
