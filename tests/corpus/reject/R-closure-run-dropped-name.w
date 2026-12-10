// corpus.md §5.K.69 R-closure-run-dropped-name ❌ W-Name, R-Escape: the outer `a`, a closure capturing the inner one, is called by a guard's closure: the inner literal's `a` was never bound, and resolves to nothing where it runs, not to the outer `a`

// Found by the mutation fuzzer (`WEIR_MUT_SEED=20261749` mutant 14274 of A-with-closure-no-cap, a checker hang at 4bf90fa3 and since decision 740): `ClosureSite::remap` dropped the binding of a name its capturing closure does not capture but kept the name visible, so a body run at its call (`run_closure_here`) resolved `a` to the binding the call site gives it, the closure itself, and ran it again without end. No monitor: the run never starts.
//~ ERROR R-Escape @7
//~ ERROR W-Name @7
fn main() -> Int {
    let a = { let a = { || -> Int { a() } }; || -> Int { a() } };
    a() on_abort { let a = || -> Int { a() }; }
}
