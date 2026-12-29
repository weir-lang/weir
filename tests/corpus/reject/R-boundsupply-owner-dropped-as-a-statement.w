// corpus.md §5.K.208 R-boundsupply-owner-dropped-as-a-statement ❌ R-BoundSupply: `id(a);` ends the arena that `id` answers, which frees through `al` inside a limit that names no such effect
// Found by breaking the self-hosted check: without what `loses` (carry.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED outcome
limit q = names any ground {block, halt} ;
fn id(a: Arena) -> Arena { a }
fn main[al: Alloc]() -> Int { let a = arena[al](); within q { id(a); 0 } }
