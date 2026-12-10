// corpus.md §5.K.19 R-par-nested-fork-tick ❌ R-Par

// --- case ---
// As R-par-release-tick, but branch 1 acquires through `c` the clock of a nested `par`'s branch, which knows branch 0 only as of the nested fork, so the fork must advance the parent's clock. Unchecked, data-race monitor. (executor mutation pass; kills `Hb::fork`'s `+=` → `*=`) As R-par-release-tick, but branch 1 acquires through `c` the clock of a branch of a nested `par`: it knows branch 0 only as of the nested fork, not its write of `x` after the nested join (R-Par; data-race monitor).
//~ ERROR R-Par @16
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let f = atomic(0);
        let c = atomic(0);
        let x = 0;
        par[th] i in 0..2 {
            if i == 0 {
                par[th] j in 0..1 { let o = fetch_add(&c, 1, SeqCst); () };
                x = 1;
                atomic_store(&f, 1, Relaxed)
            } else if atomic_load(&f, Relaxed) > 0 {
                let n = atomic_load(&c, SeqCst);
                let y = x;
                ()
            } else {
                ()
            }
        };
        atomic_load(&c, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
