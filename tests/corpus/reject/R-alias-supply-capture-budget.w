// corpus.md §5.J R-alias-supply-capture-budget ❌ R-BoundSupply: a closure performing through a handler instance it captures, made over a capability whose clause calls a `halt` extern, is passed to a function within `names only {Rc2, Wt, Free, Signal} ground {heap, block}`
// The closure is an extent entered where it is passed, handed what it captures: the instance `k`, whose clause row holds its constructor capability's, `{halt, Wt}` (R-BoundSupply clauses 1, 3). The limit names both effects, so `halt` alone leaves it. Unchecked, `effect-row` fires at the extern call inside `g`.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
limit soft = names only {Rc2, Wt, Free, Signal} ground {heap, block};
effect Rc2 { tail op go() -> Unit; }
effect Wt { tail op wait() -> Unit; }
extern "C" fn halt_now(a: Int) -> Int with { halt } { a }
handler S for Wt shared { tail wait() { halt_now(1); () } }
handler K[w: Wt] for Rc2 shared { tail go() { w.wait() } }
fn g(f: fn() -> Unit) -> Unit within soft { f() }
fn main() -> Unit {
    with s = S {
        with k = K[s] { g(|| -> Unit { k.go() }) }
    }
}
