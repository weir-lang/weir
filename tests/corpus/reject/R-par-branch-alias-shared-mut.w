// corpus.md §5.K.103 R-par-branch-alias-shared-mut ❌ R-Par: a `par` branch binds the `&mut` the branches share to a local of its own and writes through that
// R-par-closure-moved-shared-mut without the closure: the write lands on `x`, whichever local it goes through (decision 779). Data-race monitor.
//~ ERROR R-Par @14
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let mz = m;
            *mz = 1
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
