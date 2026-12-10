// corpus.md §5.D R-box-value-not-alloc ❌ W-Cap

// `new[c] (e)` allocates through an `Alloc` capability, as `new[c] S { … }` does (R-new-not-alloc): a `Throw` boxes nothing.
//~ ERROR W-Cap @6
//~ UNCHECKED ill-formed
fn main[t: Throw]() -> Int { let b = new[t] (1); let x = *b; destroy b; x }
