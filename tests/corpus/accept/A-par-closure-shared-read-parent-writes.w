// corpus.md §5.K.103 A-par-closure-shared-read-parent-writes ✅ R-par-closure-moved-shared-mut's neighbour: the branches' closures only read the storage, through a shared reborrow; the clause writes it through the `&mut` after the `par`
// Value 0: only the clause writes `x`, after the branches have joined.
//~ EVERY value 0
effect E {
    tail op go() -> Unit;
}
fn callr(f: fn() -> Int) -> Int {
    f()
}
handler H[th: Threads] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let r = &*m;
            let f = || -> Int {
                let a = r;
                *a
            };
            let v = f();
            let w = callr(f);
            ()
        };
        *m = 2;
        ()
    }
}
fn main[th: Threads]() -> Int {
    with e = H[th] {
        e.go();
        0
    }
}
