// corpus.md §5.K.81 R-par-branch-write-through-moved-borrow ❌ R-Par: a `par` branch moves the shared `&mut m` into its own local and writes through that
// What the branches share is what was declared before the `par`, reached by name or through any borrow (decision 769): the write through `mza1`, declared in the branch, reaches `x`. The write check compared only the root local's index with the `par` mark, as decision 765 found for a child's captures. Found by the mutation fuzzer (seed 20261770, mutant 621008 of R-spawn-par-branch-shared-mut-alias, `stmt-hoist`; there a closure called by name did the same). Data-race monitor.
//~ ERROR R-Par @16
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}

handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            {
                let mza1 = m;
                *mza1 = 1;
                ()
            }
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
