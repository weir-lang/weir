// corpus.md §5.R.2 R-par-capture-write ❌ R-Par

// A branch assigns `c`, a local of the enclosing `finally`. Data-race monitor. A branch assigns `c`, a local of the enclosing `finally` that both branches share (R-Par).
//~ ERROR R-Par @9
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { let c = 0; par[th] i in 0..2 { c = c +% i } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
