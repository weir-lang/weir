// corpus.md §5.K.103 R-par-closure-named-callee-alias ❌ R-Par: R-par-closure-moved-shared-mut with the closure handed to a callee instead of called by name
// The callee runs the body; the literal's check and the hand-over both see the write of `x` (decision 779). Data-race monitor.
//~ ERROR R-Par @19
//~ ERROR R-Par @21
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
fn call(f: fn() -> Unit) -> Unit {
    f()
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let f = || -> Unit {
                let a = m;
                *a = 1;
            };
            call(f)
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
