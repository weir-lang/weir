// corpus.md §5.V R-lock-payload-borrow-stored-out-par ❌ R-Par, R-Escape: R-lock-payload-borrow-stored-out on two `par` branches: each branch keeps a borrow of the shared payload past its lock and writes through it, a data race
//~ ERROR R-Par @12
//~ ERROR R-Escape @12
// Decision 3725 (hole, found by review during the joint simplification attempt, decision 3720; HuntLock's PAR_esc_callee). Accepted at 32be903a.
//~ UNCHECKED violation data-race
fn st(c: &mut Int, out: &mut &mut Int) -> Unit { *out = c }
effect G { tail op go() -> Int; }
handler GH[th: Threads, l: Lock] for G shared cross {
    tail go() {
        let mu = mutex(0);
        par[th] i in 0..2 {
            let z = 0; let o = &mut z; l.with_lock(&mu, |c: &mut Int| -> Unit { st(c, &mut o) }); *o = *o +% 1
        };
        let v = l.with_lock(&mu, |c: &mut Int| -> Int { *c }); destroy mu; v
    }
}
fn main[th: Threads, l: Lock]() -> Int {
    with g = GH[th,l] { g.go() }
}