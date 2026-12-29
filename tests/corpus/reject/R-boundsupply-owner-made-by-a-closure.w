// corpus.md §5.K.208 R-boundsupply-owner-made-by-a-closure ❌ R-BoundSupply: the arena that `f` answers allocates through `al` where `alloc_ref(b, …)` runs inside a limit that names no such effect
// Found by breaking the self-hosted check: without what `Nodes::answers` (carry.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
limit q = names any ground {block, halt} ;
struct K: forget copy { v: Int }
fn main[al: Alloc]() -> Int { let f = || -> Arena { arena[al]() }; let b = f(); within q { let r = alloc_ref(b, K { v: 1 }); r.v } }
