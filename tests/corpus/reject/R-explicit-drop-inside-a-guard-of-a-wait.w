// corpus.md §5.K.208 R-explicit-drop-inside-a-guard-of-a-wait ❌ W-ExplicitDrop: a guard is code like any other: the tracked arena it makes is owed its `destroy` before the guard ends
// Found by breaking the self-hosted check: with a mutant of `is_proof` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED violation explicit-drop
fn main[al: Alloc]() -> Unit {
    with io = WorkStealing {
        io.readable() on_abort { let t = tracked_arena[al](); };
    };
}
