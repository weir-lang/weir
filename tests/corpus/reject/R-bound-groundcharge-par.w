// corpus.md §5.G R-bound-groundcharge-par ❌ R-GroundCharge, R-Bound: a `par` inside `within realtime { … }` in a handler's `finally`
// `par` starts OS threads whatever handler serves its `Threads` capability, so it is charged `{thread, heap, block}` where it is written (R-GroundCharge), outside `realtime`. The `Threads` capability the block uses is handed to it (R-BoundSupply), so inference narrows `C`'s `th` to rows `realtime` admits, which the root `Threads` supplied at `main`'s `with` misses (R-Bound). Unchecked, `effect-row` fires at the `par`.
//~ ERROR R-Bound @15
//~ ERROR R-GroundCharge @11
//~ UNCHECKED violation effect-row
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally {
        within realtime {
            par[th] i in 0..2 { () }
        }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
