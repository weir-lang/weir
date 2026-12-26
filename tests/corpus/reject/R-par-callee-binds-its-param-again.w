// corpus.md §5.K.207 R-par-callee-binds-its-param-again ❌ R-Par: the branches call a function that writes through a parameter whose name an inner block binds again
// A name bound again stands for the parameter outside that block.
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
fn wr(p: &mut Int) -> Unit { { let p = 1; () };
    *p = 1;
}
handler H[th: Threads] for E shared cross {
    tail go() { { () };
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

