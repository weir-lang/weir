// corpus.md §5.R.2 R-par-suspend-outer ❌ R-Par

// A branch performs `io.readable()` on a `LocalExecutor` outside the handler: a thread is not a task. Unchecked, the ambient monitor fires (a suspension out of a `par` branch). A branch suspends on `io`, whose handler is outside the branch: a thread is not a task, so nothing outside it suspends with it (R-Par).
//~ ERROR R-Par @9
//~ UNCHECKED violation ambient
effect E { tail op get() -> Int; }
handler C[th: Threads, io: Io] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { io.readable() } }
}
fn main[th: Threads]() -> Int { with io = LocalExecutor { with c = C[th, io] { c.get() } } }
