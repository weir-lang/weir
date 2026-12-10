// corpus.md §5.J R-alias-supply-capture-owner ❌ R-BoundSupply: a closure allocating through an arena over the root `Alloc` (row `{block}`) it captures is passed to a function within `{ Alloc }`
// The closure carries the arena's backing into the call (R-BoundSupply clause 2; decision 5062): its residual `{Alloc}` is within `soft`, the backing's row is not. Unchecked, `effect-row` fires at the root's `block`.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
limit soft = names only {Alloc} ground {};
struct Q: forget copy { x: Int }
fn g(f: fn() -> Int) -> Int within soft { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    g(|| -> Int { let q = alloc_ref(a, Q { x: 1 }); q.x })
}
