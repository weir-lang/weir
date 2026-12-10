// corpus.md §5.K.103 R-par-nested-closure-alias ❌ R-Par: a closure nested in one a `par` branch calls by name binds the shared `&mut` to a local of its own and writes through that
// Each closure body sees what the branches share, through its captures (decision 779). Data-race monitor.
//~ ERROR R-Par @18
//~ ERROR R-Par @20
//~ ERROR R-Par @22
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let f = || -> Unit {
                let g = || -> Unit {
                    let a = m;
                    *a = 1;
                };
                g()
            };
            f()
        };
        ()
    }
}
fn main[th: Threads]() -> Int {
    with e = H[th] {
        e.go();
        0
    }
}
