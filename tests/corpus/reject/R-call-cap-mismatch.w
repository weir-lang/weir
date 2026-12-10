// corpus.md §5.K.4 R-call-cap-mismatch ❌ W-Cap, R-UnusedCap: the supplied capability must implement the parameter's effect


//~ ERROR R-UnusedCap @6
//~ ERROR W-Cap @7
fn f[t: Throw]() -> Unit { () }
fn main[s: Stderr]() -> Unit { f[s]() }
//| fn f[t: Throw]() -> Unit { () }
//| fn main[s: Stderr]() -> Unit { f[s]() }
