// corpus.md §5.M.1 R-new-not-alloc ❌ W-Cap

// `new` allocates through an `Alloc` capability.
//~ ERROR W-Cap @7
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main[t: Throw]() -> Unit { let b = new[t] P { x: 1 }; destroy b }
