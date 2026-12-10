// corpus.md §5.K.103 R-par-closure-moved-shared-mut ❌ R-Par: a closure a `par` branch calls by name binds the `&mut` the branches share to a local of its own and writes through that
// The mutation fuzzer's `stmt-hoist` of R-spawn-par-branch-shared-mut-alias (`WEIR_MUT_SEED=1` mutant 329237). R-Par compared the local a write goes through with what the branches share, not the storage the write lands on: `mza1` is declared in the body, which runs in the branch, so `*mza1 = 1` wrote nothing shared (decision 779). Data-race monitor.
//~ ERROR R-Par @16
//~ ERROR R-Par @18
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
                let mza1 = m;
                *mza1 = 1;
            };
            f();
            ()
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
//| handler H: shared cross for E with th: Threads {
//|     fn go() {
//|         let x = 0;
//|         let m = &mut x;
//|         par[th] i in 0..2 { let f = || { let a = m; *a = 1; }; f(); }
//|     }
//| }   // R-Par: `*a = 1` writes `x`, which the branches share
