// corpus.md §5.M.1 R-cap-as-value ❌ W-Cap, R-UnusedCap

// A capability is second-class: it is not a value.
//~ ERROR R-UnusedCap @7
//~ ERROR W-Cap @7
//~ UNCHECKED ill-formed
fn main[t: Throw]() -> Unit { let x = t; () }
