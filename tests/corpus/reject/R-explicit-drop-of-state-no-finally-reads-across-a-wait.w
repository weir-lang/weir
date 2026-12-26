// corpus.md §5.K.208 R-explicit-drop-of-state-no-finally-reads-across-a-wait ❌ W-ExplicitDrop: `finally` never touches the `Rc` in `G`'s state, so the wait in the body holds nothing that a thread may not take along; that it is left is the one fault
// Found by breaking the self-hosted check: with a mutant of `finishes` (moves.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
effect X { tail op x() -> Unit; }
handler G[fr: Free](c: Rc[_] Int, n: Int) for X shared { tail x() { () } finally { () } }
fn main[alloc: Alloc, fr: Free]() -> Unit { with mv = WorkStealing {
    with g = G[fr](rc[alloc](1), 2) { mv.readable() }
} }
