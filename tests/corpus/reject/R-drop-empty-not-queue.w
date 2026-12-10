// corpus.md §5.M.1 R-drop-empty-not-queue ❌ W-Type

// `drop_empty` of a local that is not a queue.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Unit { let x = 1; drop_empty(x) }
