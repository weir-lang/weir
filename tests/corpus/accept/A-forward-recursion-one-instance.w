// corpus.md §5.V A-forward-recursion-one-instance ✅ value 29: R-forward-recursion-grows's neighbours, each one instance per function: the forwarding handler installed once outside the recursion; one installed around the recursive call that the recursion is not handed; and a closure whose capability parameter shares its name with that handler's binder, handed the function's own
// Decision 15353 (W-Type clause 13, its capability sentence): `walk` is handed `Fwd[b]` from `main` and passes its own `l` on, an edge that does not grow; `mark` installs `Fwd[l]` at each level but performs on it beside the recursive call, which takes `l`; `step`'s `h` is the closure's own parameter, supplied `l`, not the `with`'s `h`. Each builds and runs natively as `weir run` runs it.
//~ OUTCOME value 29
effect Log { tail op log(x: Int) -> Int; }
handler Base for Log { tail log(x: Int) { x } }
handler Fwd[down: Log] for Log { tail log(x: Int) { down.log(x +% 1) } }
fn walk[l: Log](n: Int) -> Int {
    if n == 0 { l.log(1) } else { walk[l](n -% 1) +% l.log(n) }
}
fn mark[l: Log](n: Int) -> Int {
    if n == 0 { 0 } else { with h = Fwd[l] { mark[l](n -% 1) +% h.log(0) } }
}
fn hop[l: Log](n: Int) -> Int {
    if n == 0 { l.log(1) } else {
        with h = Fwd[l] {
            let step = fn[h: Log] |m: Int| -> Int { hop[h](m) };
            step[l](n -% 1) +% h.log(0)
        }
    }
}
fn main() -> Int { with b = Base { with f = Fwd[b] { walk[f](5) } +% mark[b](3) +% hop[b](3) } }
