// corpus.md §5.V A-weak-sb-relaxed ✅ core.md §4 *Weak memory*: store buffering with `Relaxed` accesses; `weir explore --weak` meets both loads reading the initial 0 (value 1), as x86-64's store buffers show natively
// SB: each branch stores 1 to its own cell, then loads the other's. In an interleaving one load comes after both stores; a load whose strand does not know the other's store may read the store before it (`stale-read`), so both read 0: value 1.
//~ WEAK 1
//~ OUTCOME value 0
//~ OUTCOMES value 0 | value 1
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let y = atomic(0);
        let r = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed);
                let a = atomic_load(&y, Relaxed);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, Relaxed);
                let b = atomic_load(&x, Relaxed);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
