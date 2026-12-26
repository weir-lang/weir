// corpus.md §5.K.208 R-unused-free-of-a-handler-that-leaks ❌ W-ExplicitDrop: `finally` leaves the `Rc` that the handler owns, which is what `fr` would be for: the unused `Free` is not told beside the drop that is missing
// Found by breaking the self-hosted check: with a mutant of `unconsumed` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
effect X { tail op x() -> Unit; }
handler G[fr: Free](c: Rc[_] Int, n: Int) for X shared { tail x() { () } finally { () } }
fn main[alloc: Alloc, fr: Free]() -> Unit { with g = G[fr](rc[alloc](1), 2) { g.x() } }
