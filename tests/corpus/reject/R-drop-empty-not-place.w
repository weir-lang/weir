// corpus.md §5.M.1 R-drop-empty-not-place ❌ W-Type

// `drop_empty` consumes a queue variable or a `self.f` field, not a computed value.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Unit { drop_empty(1 +% 1) }
