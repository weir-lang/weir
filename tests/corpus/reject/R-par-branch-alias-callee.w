// corpus.md §5.K.103 R-par-branch-alias-callee ❌ R-Par: a `par` branch hands a callee its own local bound to the shared `&mut`; the callee writes through it
// What an `&mut` argument lets the callee write is compared with what the branches share by the storage it reaches, not by the argument's local (decision 779). Data-race monitor.
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
fn wr(p: &mut Int) -> Unit {
    *p = 1;
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let mz = m;
            wr(mz)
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
