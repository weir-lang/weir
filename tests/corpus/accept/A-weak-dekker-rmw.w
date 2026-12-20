// corpus.md §5.V A-weak-dekker-rmw ✅ core.md §4 *Weak memory*: Dekker's handshake through `fetch_add(0)` below `SeqCst` lets both branches read 0 (value 1): a read-modify-write may read an older store and go right after it, before a later store its thread does not know
// Each branch stores 1 to its own flag with `Release`, then reads the other's with `fetch_add(0, AcqRel)`, the idiom taken to return the latest value. RC11 lets the second branch's read-modify-write read the initial store and go before the first branch's store in its cell's order, while the first one read the initial store of the other cell before the second branch stored there, so both read 0 and both would enter (WeakReview's `dekker-rmw`, decision 15378).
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
                let a = fetch_add(&y, 0, AcqRel);
                let o = fetch_add(&r, a, Relaxed);
                ()
            } else {
                atomic_store(&y, 1, Release);
                let b = fetch_add(&x, 0, AcqRel);
                let o = fetch_add(&r, b, Relaxed);
                ()
            }
        };
        if atomic_load(&r, SeqCst) == 0 { 1 } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
