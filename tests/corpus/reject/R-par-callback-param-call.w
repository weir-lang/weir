// corpus.md §5.S.1 R-par-callback-param-call ❌ R-Par

// A `shared cross` clause calls its callback op argument `f` in each branch of `par[th] i in 0..2`, and the closure behind it writes `b`: a callback's captures are unknown, so its call counts as a write (decision 149; found by mutation). Unchecked: violation data-race. The same program with a reading closure is rejected too (conservative).
//~ ERROR R-Par @8
//~ UNCHECKED violation data-race
effect E { tail op run(f: fn() -> Unit within edges {}) -> Unit; }
handler P[th: Threads] for E shared cross {
    tail run(f: fn() -> Unit) { par[th] i in 0..2 { f() } }
}
fn main[th: Threads]() -> Int { let b = 0; with h = P[th] { h.run(|| -> Unit { b = b +% 1 }) }; b }
