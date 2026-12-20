// corpus.md §5.V A-weak-lb-relaxed ✅ core.md §4 *Weak memory*: load buffering with `Relaxed` accesses never reads 1 twice: a load reads only a store made before it, so the read-from and program orders make no cycle (RC11's choice, no out-of-thin-air value)
// LB: each branch loads the other's cell, then stores 1 to its own. Both loads reading 1 needs each load to read a store made after it; `weir explore` never offers one, as RC11 forbids (Lahav et al., PLDI 2017) and as C++20 [atomics.order] p9 asks. AArch64 may show it natively (systems.md §4.5). Value 0 on every path.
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
                let a = atomic_load(&x, Relaxed);
                atomic_store(&y, 1, Relaxed);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                let b = atomic_load(&y, Relaxed);
                atomic_store(&x, 1, Relaxed);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 2 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
