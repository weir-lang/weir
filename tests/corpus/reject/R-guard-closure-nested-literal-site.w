// corpus.md §5.K.66 R-guard-closure-nested-literal-site ❌ R-OnAbort: an `on_abort` block calls a closure whose body throws past its own guard, which holds a second closure literal
// The guard runs at the throw's abort point and calls `f`, whose body is checked there; the abort leaving `f` leaves the guard. Accepted at 6ecc65e6 (found by the mutation fuzzer in decision 742's gate run, WEIR_MUT_SEED=20261101, mutant 951242 of A-init-guard-closure-local, `stmt-copy`): the closure bodies were cached by block address, and a guard frame's copy of the inner guard, freed when its frame popped, left the inner literal's body at an address the outer guard's copy then reused, so the call ran the inner literal's body (decision 743). Cleanup-escape monitor.
//~ ERROR R-OnAbort @14
//~ UNCHECKED violation cleanup-escape
struct S: forget copy {
    a: Int,
    b: Int,
}

fn main[t: Throw]() -> Int {
    t.throw("m") on_abort {
        let f = || -> Int {
            let s: S = uninit;
            t.throw("m") on_abort {
                let f = || -> Int {
                    let s: S = uninit;
                    s.a = 1;
                    s.b = 2;
                    s.a
                };
                let v = 0;
                ()
            };
            s.a = 1;
            s.b = 2;
            s.a
        };
        let v = f();
        ()
    };
    0
}
