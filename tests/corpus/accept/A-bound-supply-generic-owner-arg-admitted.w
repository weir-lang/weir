// corpus.md §5.J A-bound-supply-generic-owner-arg-admitted ✅ R-BoundSupply: R-bound-supply-generic-owner-arg with a limit admitting the backing, the root `Alloc`, and its row (decision 11383; value 1)
// The hold of the backing an argument at a type parameter carries is monotone in the limit: where `B` admits the backing's atom and clause row, the call is accepted.
//~ OUTCOME value 1
limit wide = names only {Alloc} ground {heap, block, halt};
fn rt<T>(x: T) -> Unit within wide { destroy x }
fn main[al: Alloc]() -> Int { let a = arena[al](); with a { let y = alloc_ref(a, 1); () }; rt<Arena>(a); 1 }
