// corpus.md §5.K.103 A-par-closure-return ✅ R-Par: a closure a `par` branch calls by name `return`s from its own body, which runs in the branch, not from the branch
// R-Par's `return` rule held a closure body run at its call in a branch to the branch's (decision 779). Value 0.
//~ EVERY value 0
effect E {
    tail op go() -> Unit;
}
handler H[th: Threads] for E shared cross {
    tail go() {
        par[th] i in 0..2 {
            let f = || -> Int {
                return i +% 1;
            };
            let v = f();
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
