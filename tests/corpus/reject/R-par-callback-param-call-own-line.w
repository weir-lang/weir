// corpus.md §5.S.1 R-par-callback-param-call-own-line ❌ R-Par

// `R-par-callback-param-call` with the call on a line of its own: the call's write of the callback's unknown captures is reported at the call, apart from the branches' sharing of `f` at the `par` (decision 149; found by mutation, round r11011: `held_writes` taking a callback's writes from its type dropped that report alone, at the sharing's line). Unchecked: violation data-race.
//~ ERROR R-Par @9
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
effect E { tail op run(f: fn() -> Unit within edges {}) -> Unit; }
handler P[th: Threads] for E shared cross {
    tail run(f: fn() -> Unit) { par[th] i in 0..2 {
        f()
    } }
}
fn main[th: Threads]() -> Int { let b = 0; with h = P[th] { h.run(|| -> Unit { b = b +% 1 }) }; b }
