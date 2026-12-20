// corpus.md §5.V A-weak-dekker-rmw-seqcst ✅ core.md §4 *Weak memory*: Dekker's handshake through `fetch_add(0)` with `SeqCst` stores and read-modify-writes never lets both branches read 0: a `SeqCst` read-modify-write reads the latest store and goes last
// A-weak-dekker-rmw with every access `SeqCst`: RC11's `SeqCst` order puts one branch's store before the other branch's read-modify-write, which then reads 1. Value 0 on every path at two weak-memory deviations.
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
                let a = fetch_add(&y, 0, SeqCst);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, SeqCst);
                let b = fetch_add(&x, 0, SeqCst);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
