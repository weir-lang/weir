// corpus.md §5.R.2 R-par-in-function ❌ R-Par

// `par` in a function: only a handler's clauses and `finally` start threads. Static only: the root `Threads` runs it. `par` in a function: only a handler's clauses and `finally` start threads (R-Par). The root `Threads` runs it, so no monitor sees the difference.
//~ ERROR R-Par @5
fn go[th: Threads]() -> Unit { par[th] i in 0..2 { () } }
fn main[th: Threads]() -> Int { go[th](); 0 }
