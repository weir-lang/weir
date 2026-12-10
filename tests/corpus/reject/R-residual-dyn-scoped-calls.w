// corpus.md §5.K.33 R-residual-dyn-scoped-calls ❌ R-Residual: R-residual-dyn-helper-call-diverges where the helper calls the box as a `match` binder or a closure's parameter, and a third helper calls a callback through a `let` alias, which is no box
// Decision 2600 (kills `walk::DynCalls`' `Closure` and `Match` arms in `expr` deleted, and `closure_valued`'s `Var` arm deleted or its `== Some(true)` mutated to `!=`, decision 2590): without the binders those arms scope, `h` and `b` were unbound names, taken for items, so `by_match` and `by_closure` did not diverge for their callers; and `h = cb` was not a callback, so `by_alias` did. No run observes `diverge` (core.md §8.22): the unchecked run calls each box and ends with value ().
//~ ERROR R-Residual @9
//~ ERROR R-Residual @10
limit quiet = names only {Signal} ground {};
fn by_match(o: Option<&Box[_] dyn fn() -> Unit>) -> Unit { match o { Some(h) => h(), None => () } }
fn by_closure(g: &Box[_] dyn fn() -> Unit) -> Unit { let f = |b: &Box[_] dyn fn() -> Unit| -> Unit { b() }; f(g) }
fn by_alias(cb: fn() -> Unit) -> Unit { let h = cb; h() }
fn run(g: &Box[_] dyn fn() -> Unit) -> Unit within quiet { by_match(Some<&Box[_] dyn fn() -> Unit>(g)) }
fn run2(g: &Box[_] dyn fn() -> Unit) -> Unit within quiet { by_closure(g) }
fn run3() -> Unit within quiet { by_alias(|| -> Unit { () }) }
fn main[al: Alloc, fr: Free]() -> Unit {
    let g = dyn[al] || -> Unit { () };
    run(&g);
    run2(&g);
    run3();
    destroy[fr] g
}
