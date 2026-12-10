// corpus.md §5.L.5 R-queue-unannotated ❌ W-Type

// `let q = queue()` gives the queue no element type or kind. `queue()` takes its element type and kind from where it is used; a `let` without a type gives it none.
//~ ERROR W-Type @5
fn main() -> Unit { let q = queue(); drop_empty(q) }
