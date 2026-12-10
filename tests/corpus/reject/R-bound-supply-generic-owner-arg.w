// corpus.md §5.J R-bound-supply-generic-owner-arg ❌ R-BoundSupply: an arena handed at a type parameter to a callee within `names only {} ground {halt}`, which destroys it there (decision 11383)
// `rt` sees `T`, so it charges no owner use for the release (R-Owner clause 7: a type parameter's is its instantiating code's); the backing the argument carries is held at the call whatever the limit's names admit (R-BoundSupply clause 7), and the root `Alloc`'s `free` is outside `quiet`. Accepted at 0604ababd, where the hold was skipped wherever the limit excluded `Free`.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
limit quiet = names only {} ground {halt};
fn rt<T>(x: T) -> Unit within quiet { destroy x }
fn main[al: Alloc]() -> Int { let a = arena[al](); with a { let y = alloc_ref(a, 1); () }; rt<Arena>(a); 1 }
