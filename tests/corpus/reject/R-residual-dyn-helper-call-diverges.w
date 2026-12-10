// corpus.md §5.K.33 R-residual-dyn-helper-call-diverges ❌ R-Residual: a function whose limit excludes `diverge` calls a helper that calls a `dyn` box (decision 2590)
// Every call of a box performs `diverge` (R-Unseen clause 4), so `run` calling the box itself was R-Residual, but through `call` it was accepted: the divergence call graph, which `run` reads for its callee, had no atom for a `dyn` call. It now gives `call` `diverge`, as a `loop` would. No run observes `diverge` (core.md §8.22): the unchecked run calls the box and ends with value ().
//~ ERROR R-Residual @6
limit quiet = names only {Signal} ground {};
fn call(g: &Box[_] dyn fn() -> Unit) -> Unit { g() }
fn run(g: &Box[_] dyn fn() -> Unit) -> Unit within quiet { call(g) }
fn main[al: Alloc, fr: Free]() -> Unit {
    let g = dyn[al] || -> Unit { () };
    run(&g);
    destroy[fr] g
}
