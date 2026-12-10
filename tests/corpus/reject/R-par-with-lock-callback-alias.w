// corpus.md §5.K.103 R-par-with-lock-callback-alias ❌ R-Par: a `with_lock` callback a `par` branch passes binds the shared `&mut` to a local of its own and writes through that
// `with_lock` runs its callback literal where it is called (W-ClosureBorrow clause 4); its write through `a` lands on `x`, not on the payload the lock guards (decision 779). Data-race monitor.
//~ ERROR R-Par @16
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
handler H[th: Threads, l: Lock] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            let mu = mutex(0);
            l.with_lock(&mu, |p: &mut Int| -> Unit {
                let a = m;
                *a = 1;
            })
        };
        ()
    }
}
fn main[th: Threads, l: Lock]() -> Int {
    with e = H[th, l] {
        e.go();
        0
    }
}
