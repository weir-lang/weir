// corpus.md §5.J R-name-ground-atom ❌ W-Name, R-BoundSupply: a program declares `effect block`, the ground atom of a root row
// `diverge`, `block` and `foreign` are ground atoms, facts about the running code no program declares an effect for (W-Name clause 8; decision 5423). Before ground atoms were spelled lowercase, `effect Block {}` made every root row's `Block` a program effect R-Residual clause 5 admits, so the root `Stdout` was within `{ Stdout }`; it is R-BoundSupply now whatever the declaration, and `effect-row` charges `block` as the ground atom.
//~ ERROR W-Name @6
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
effect block {}
limit io = names only {Stdout} ground {};
fn g[o: Stdout]() -> Int within io { o.write("x"); 1 }
fn main[o: Stdout]() -> Int { g[o]() }
