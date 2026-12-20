// corpus.md §5.V A-weak-sb-seqcst-fence ✅ core.md §4 *Weak memory*: store buffering with `Relaxed` accesses and a `SeqCst` fence between each store and load never reads 0 twice: the second fence's strand learns every store the first fence's knew
// SB as A-weak-sb-relaxed with `fence(SeqCst)` after each store (C++20 [atomics.fences] p7). The fence that comes second learns the other branch's store from the `SeqCst` view the first published, so its load reads it. Value 0 on every path at two weak-memory deviations.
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
                atomic_store(&x, 1, Relaxed);
                fence(SeqCst);
                let a = atomic_load(&y, Relaxed);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, Relaxed);
                fence(SeqCst);
                let b = atomic_load(&x, Relaxed);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
