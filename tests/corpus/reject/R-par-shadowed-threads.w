// corpus.md §5.R.2 R-par-shadowed-threads ❌ R-Par `par[x]` under an inner `with x` names the inner token, not the handler's `Threads` capability `x`: the checker looked `x` up in the `Δ_inst` scope alone (decision 273; ambient when run unchecked)
//~ ERROR R-Par @9
//~ UNCHECKED violation ambient
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler X for T { tail tick() { () } }
handler C for E shared cross {
    tail get() { 0 }
    finally { with x = X { par[x] i in 0..2 { x.tick() } } }
}
fn main() -> Int { with c = C { c.get() } }
