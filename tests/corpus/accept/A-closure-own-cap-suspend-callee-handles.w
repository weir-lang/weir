// corpus.md §5.C A-closure-own-cap-suspend-callee-handles ✅ R-Call: a closure's S and A edges through its own capability parameter stop at the callee's executor it is supplied, so the caller's `Rc` stays unguarded and does not migrate
// `run` installs a `LocalExecutor` and supplies it for the closure's `i`: the `once` wait suspends and may be cancelled there, not at `main`'s `WorkStealing` (decision 1020; W-ExplicitDrop before; value 3).
//~ OUTCOME value 3
fn run(f: fn[i: Io]() -> Int) -> Int { with l = LocalExecutor { f[l]() } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](1);
        let v = run(fn[i: Io] || -> Int { i.readable(); 2 });
        let x = *c;
        destroy c;
        v +% x
    }
}
