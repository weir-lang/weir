// corpus.md §5.K.208 R-par-in-the-finally-of-an-exclusive-handler ❌ R-Par: a handler that is not `shared` has one user at a time, and its `finally` starts branches that run beside each other with its state
// Found by breaking the self-hosted check: with a mutant of `runs_beside` (par.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Par @8
//~ UNCHECKED outcome
effect E { tail op get() -> Int; }
handler C[th: Threads] for E cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 {} }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
