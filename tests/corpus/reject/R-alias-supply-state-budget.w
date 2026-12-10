// corpus.md §5.J R-alias-supply-state-budget ❌ R-BoundSupply: a handler instance made over a capability whose clause calls a `block` extern is supplied to a function within `names only {Rc2, Wt, Signal} ground {}`
// The instance holds its constructor capability `s` and runs it in its clause, so its clause row has `s`'s, `{block, Wt}` (R-BoundSupply clauses 2, 3). The limit names both effects, so `block` alone leaves it. Unchecked, `effect-row` fires at the extern call inside `g`.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
limit soft = names only {Rc2, Wt, Signal} ground {};
effect Rc2 { tail op go() -> Unit; }
effect Wt { tail op wait() -> Unit; }
extern "C" fn sleep_ms(a: Int) -> Int with { block } { a }
handler S for Wt shared { tail wait() { sleep_ms(1); () } }
handler K[w: Wt] for Rc2 shared { tail go() { w.wait() } }
fn g[k: Rc2]() -> Unit within soft { k.go() }
fn main() -> Unit {
    with s = S {
        with k = K[s] { g[k]() }
    }
}
