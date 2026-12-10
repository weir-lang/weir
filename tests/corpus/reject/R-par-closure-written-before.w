// corpus.md §5.S.1 R-par-closure-written-before ❌ R-Par

// `finally` declares `w = || -> Unit { c = c + 1 }` before `par`, and each branch calls `w()`: the branches share `c` (decision 148). Unchecked: violation data-race.
//~ ERROR R-Par @12
//~ ERROR R-Par @13
//~ UNCHECKED violation data-race
effect E { tail op ping() -> Unit; }
handler P[th: Threads] for E shared cross {
    tail ping() { () }
    finally {
        let c = 0;
        let w = || -> Unit { c = c +% 1 };
        par[th] i in 0..2 { w() }
    }
}
fn main[th: Threads]() -> Unit { with h = P[th] { h.ping() } }
