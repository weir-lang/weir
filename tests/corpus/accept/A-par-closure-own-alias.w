// corpus.md §5.K.103 A-par-closure-own-alias ✅ R-par-closure-moved-shared-mut's neighbour: each branch's closures write, through locals of their own, an `&mut` of the branch's own local, called by name and handed to a callee
// Value 0: the branches share nothing they write; the index `i` is each branch's own too.
//~ EVERY value 0
effect E {
    tail op go() -> Unit;
}
fn wr(p: &mut Int) -> Unit {
    *p = 1;
}
fn call(f: fn() -> Unit) -> Unit {
    f()
}
handler H[th: Threads] for E shared cross {
    tail go() {
        par[th] i in 0..2 {
            i = i +% 1;
            let y = 0;
            let p = &mut y;
            let f = || -> Unit {
                let a = p;
                *a = 1;
            };
            f();
            call(|| -> Unit {
                let b = p;
                *b = 2;
            });
            let q = p;
            wr(q)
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
