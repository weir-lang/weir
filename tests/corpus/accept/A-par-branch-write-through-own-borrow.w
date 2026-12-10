// corpus.md §5.K.81 A-par-branch-write-through-own-borrow ✅ R-Par: R-par-branch-write-through-moved-borrow's neighbour: the borrow written through is of a local the branch declares
// Value 0.
//~ OUTCOME value 0
effect E {
    tail op go() -> Unit;
}

handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            {
                let y = 0;
                let mza1 = &mut y;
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
