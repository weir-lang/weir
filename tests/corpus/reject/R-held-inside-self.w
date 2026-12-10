// corpus.md §5.K.192 R-held-inside-self ❌ W-Name: a capability parameter's bound `inside(ex)` naming itself
// Decision 1920's survivor: the guard `*n == p.name` → `false` in `check_inside` let the name fall to the next arm, where `ex` is a capability parameter of the signature, so the bound was accepted; no `with` is inside itself.
//~ ERROR W-Name @6
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
effect Clk { tail op tick() -> Unit; }
fn go[ex: Exec inside(ex), c: Clk]() -> Unit { c.tick() }
fn main() -> Int { 0 }
