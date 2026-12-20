// corpus.md §5.V A-weak-sb-seqcst ✅ core.md §4 *Weak memory*: store buffering with `SeqCst` stores and loads never reads 0 twice: a `SeqCst` load reads no store older than the cell's latest `SeqCst` store
// SB as A-weak-sb-relaxed, every access `SeqCst`: the interleaving is the `SeqCst` order, and whichever store comes second in it comes before the other branch's load, which reads it or later. Value 0 on every path at two weak-memory deviations.
//~ WEAK 2
//~ EVERY value 0
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let y = atomic(0);
        let r = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, SeqCst);
                let a = atomic_load(&y, SeqCst);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, SeqCst);
                let b = atomic_load(&x, SeqCst);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
