// corpus.md §5.K.208 R-unused-free-of-a-function-that-leaks ❌ W-ExplicitDrop: `c` is never destroyed, which is what `fr` would be for: the unused `Free` is not told beside the drop that is missing
// Found by breaking the self-hosted check: with a mutant of `unused` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
fn main[alloc: Alloc, fr: Free]() -> Rc[_] Int {
    let x = 1;
    let c = rc[alloc](x);
    rc[alloc](x)
}
