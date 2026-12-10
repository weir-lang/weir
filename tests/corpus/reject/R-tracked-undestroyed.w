// corpus.md §5.K.2 R-tracked-undestroyed ❌ W-ExplicitDrop

// Releasing a tracked region runs destructors, so its owner must be destroyed explicitly.
//~ ERROR W-ExplicitDrop @6
//~ UNCHECKED violation explicit-drop
fn main[al: Alloc]() -> Unit { let r = tracked_arena[al](); () }
//| fn main() -> Unit { let r = tracked_arena(); () }
