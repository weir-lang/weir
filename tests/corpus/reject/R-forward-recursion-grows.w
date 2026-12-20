// corpus.md §5.V R-forward-recursion-grows ❌ W-Type: `lvl` installs a forwarding handler over its own `Log` around its recursive call and hands that instance on, so every level is a new instance (`lvl[Fwd[Fwd[…]]]`) and monomorphisation never ends; `deep` hands on one forwarding over another, and is reported too
// Decision 15353 (W-Type clause 13, its capability sentence): the capability graph's edge from `lvl`'s `l` back to itself through `with h = Fwd[l]` grows, as an expansive type argument does; `deep`'s through `Fwd[Fwd[l]]`, one report per function. `weir run` runs them; `weir build` refused them at 128 nested instances, and `weir check` now refuses each at its call.
//~ ERROR W-Type @10
//~ ERROR W-Type @15
effect Log { tail op log(x: Int) -> Int; }
handler Base for Log { tail log(x: Int) { x } }
handler Fwd[down: Log] for Log { tail log(x: Int) { down.log(x +% 1) } }
fn lvl[l: Log](n: Int) -> Int {
    if n == 0 { l.log(1) } else {
        let a = with h = Fwd[l] { lvl[h](n -% 1) };
        a +% l.log(n)
    }
}
fn deep[l: Log](n: Int) -> Int {
    if n == 0 { l.log(1) } else { with h = Fwd[l] { with g = Fwd[h] { deep[g](n -% 1) } } }
}
fn main() -> Int { with b = Base { lvl[b](5) +% deep[b](2) } }
