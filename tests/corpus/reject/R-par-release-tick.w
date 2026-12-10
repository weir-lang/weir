// corpus.md §5.K.19 R-par-release-tick ❌ R-Par

// --- case ---
// Branch 0 writes `x` after a `fetch_add` and then sets flag `f` with a `Relaxed` store; branch 1 reads `x` once a `Relaxed` load of `f` (which acquires nothing) sees it, after acquiring `c`: it knows branch 0 only as of the `fetch_add`, so the release must advance branch 0's clock. Unchecked, data-race monitor. (executor mutation pass; kills `Hb::release`'s `+=` → `*=`)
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
                let o = fetch_add(&c, 1, SeqCst);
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
