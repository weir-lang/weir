// corpus.md §5.V A-weak-mp-relaxed ✅ core.md §4 *Weak memory*: message passing through `Relaxed` stores and loads; `weir explore --weak` meets the reader seeing the flag set and the data unwritten (value 1), which the interleavings alone never show
// MP [from the C11 litmus tests, Batty et al., POPL 2011]: branch 0 stores `data` then `flag`, branch 1 loads `flag` then `data`. The reader's strand knows neither store, so its load of `data` may read the store before the latest (a `stale-read` choice): value 1. With no weak-memory budget every path gives 0.
//~ WEAK 1
//~ OUTCOME value 0
//~ OUTCOMES value 0 | value 1
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let data = atomic(0);
        let flag = atomic(0);
        let seen = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&data, 1, Relaxed);
                atomic_store(&flag, 1, Relaxed)
            } else {
                let f = atomic_load(&flag, Relaxed);
                let d = atomic_load(&data, Relaxed);
                if f == 1 { if d == 0 { atomic_store(&seen, 1, Relaxed) } else { () } } else { () }
            }
        };
        atomic_load(&seen, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
