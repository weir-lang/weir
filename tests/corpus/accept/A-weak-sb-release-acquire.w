// corpus.md §5.V A-weak-sb-release-acquire ✅ core.md §4 *Weak memory*: store buffering with `Release` stores and `Acquire` loads still reads 0 twice (value 1): release and acquire order nothing between a store and a later load of another cell
// SB as A-weak-sb-relaxed with `Release` stores and `Acquire` loads: neither load reads the other branch's store before it loads, so it acquires nothing that would make it know that store. RC11 allows the outcome (Lahav et al., PLDI 2017), and x86-64 shows it for these orderings.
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
                atomic_store(&x, 1, Release);
                let a = atomic_load(&y, Acquire);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, Release);
                let b = atomic_load(&x, Acquire);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
