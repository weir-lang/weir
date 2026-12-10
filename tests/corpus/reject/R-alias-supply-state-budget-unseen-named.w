// corpus.md §5.J R-alias-supply-state-budget-unseen-named ❌ R-BoundSupply: `R-alias-supply-state-budget-unseen` under an alias naming the handed capability's effect, `{ Rc2, Wt }`
// The alias admits the atom `Wt`, but the clauses behind the capability `f` was handed (here a `block` extern call) are out of view: what it brings is admitted only where `f` is itself within the alias, whose callers hold it (R-BoundSupply clause 4), so the stand-in `names any` leaves the limit. Unchecked, `effect-row` fires at the extern call inside `g`.
//~ ERROR R-BoundSupply @12
//~ UNCHECKED violation effect-row
limit soft = names only {Rc2, Wt} ground {};
effect Rc2 { tail op go() -> Unit; }
effect Wt { tail op wait() -> Unit; }
extern "C" fn sleep_ms(a: Int) -> Int with { block } { a }
handler S for Wt shared { tail wait() { sleep_ms(1); () } }
handler K[w: Wt] for Rc2 shared { tail go() { w.wait() } }
fn g[k: Rc2]() -> Unit within soft { k.go() }
fn f[w: Wt]() -> Unit { with k = K[w] { g[k]() } }
fn main() -> Unit {
    with s = S { f[s]() }
}
