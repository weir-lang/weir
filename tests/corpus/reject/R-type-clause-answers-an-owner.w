// corpus.md §5.K.207 R-type-clause-answers-an-owner ❌ W-Type: a clause whose op answers an `Int` ends in an arena of its own
// Found by selfhost/fuzz (119014952): the self-hosted check left what names a region of the clause to R-Escape, and an owner takes its region along.
//~ ERROR W-Type @6
//~ UNCHECKED outcome
effect Give { tail op give() -> Int; }
handler G[c: Alloc] for Give { tail give() { let a = arena[c](); a } }
fn main[al: Alloc]() -> Int { with g = G[al] { let n = g.give(); 1 } }
