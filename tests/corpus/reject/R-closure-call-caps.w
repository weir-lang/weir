// corpus.md §5.M.1 R-closure-call-caps ❌ W-Arity

// A closure captures its capabilities; it takes no capability list.
//~ ERROR W-Arity @5
fn main[t: Throw]() -> Unit { let c = || -> Unit { () }; c[t]() }
