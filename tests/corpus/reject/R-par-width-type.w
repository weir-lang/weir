// corpus.md §5.R.7 R-par-width-type ❌ W-Type: a `par` width is an integer
//~ ERROR W-Type @6
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..true { () } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
