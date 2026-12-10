// corpus.md §5.R.7 R-par-width-zero-literal ❌ R-Par: a `par` whose width is the literal 0 runs no branch
//~ ERROR R-Par @6
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..0 { () } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
