// corpus.md §5.R.2 R-par-no-threads ❌ R-Par

// `par[rx]` names a `Reactor` capability, not a `Threads` one of the handler's Δ_inst. Unchecked, the ambient monitor fires (thread start with no authority). `par[rx]` names a `Reactor`, not a `Threads` capability: starting threads is the root's authority (R-Par).
//~ ERROR R-Par @9
//~ UNCHECKED violation ambient
effect E { tail op get() -> Int; }
handler C[rx: Reactor] for E shared cross {
    tail get() { 0 }
    finally { par[rx] i in 0..2 { () } }
}
fn main[rx: Reactor]() -> Int { with c = C[rx] { c.get() } }
