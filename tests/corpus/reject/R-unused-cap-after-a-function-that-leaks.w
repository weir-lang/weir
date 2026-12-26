// corpus.md §5.K.208 R-unused-cap-after-a-function-that-leaks ❌ R-UnusedCap, W-ExplicitDrop: `p` is unused in `main`, and the drop that `leak`, the item before it, owes is no reason to keep that quiet
// Found by breaking the self-hosted check: with a mutant of `Clo__5295_1.call` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @6
//~ ERROR R-UnusedCap @7
//~ UNCHECKED outcome
fn leak[al: Alloc]() -> Unit { let b = new[al] (5); }
fn main[p: Panic]() -> Int { 0 }
