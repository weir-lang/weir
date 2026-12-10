// corpus.md §5.J R-bound-supply-bounded-param-chain ❌ R-BoundSupply: R-bound-supply-bounded-param-row with a second limited function between `main` and `mk` (decision 10901)
// At `mk[a]()` inside `mk2` the miss blames `mk2`'s own `a`, whose row inference narrows to `mk`'s, so the report lands where a capability that misses it is supplied: the root `Alloc` at `mk2[al]()`. Unchecked, `effect-row` fires at the allocation inside `rt`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
struct Q: forget copy { x: Int }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within realtime { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc]() -> Unit within soft { rt[a]() }
fn mk2[a: Alloc]() -> Unit within soft { mk[a]() }
fn main[al: Alloc]() -> Int {
    mk2[al]();
    1
}
