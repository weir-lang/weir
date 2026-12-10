// corpus.md §5.R.2 A-par-inner-with-other-name ✅ `par[x]` under an inner `with y` still names the handler's `Threads` capability (decision 273)
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X for T { tail tick() { () } }
handler C[x: Threads] for E shared cross {
    tail get() { 0 }
    finally { with y = X { par[x] i in 0..2 { () } } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
