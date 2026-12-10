// corpus.md §5.R.7 R-par-width-const-zero ❌ R-Par: a `par` whose width is a `const` of value 0, which the checker knows as a literal
//~ ERROR R-Par @7
const Z: Int = 0;
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..Z { () } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
