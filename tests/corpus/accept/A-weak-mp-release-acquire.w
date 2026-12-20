// corpus.md §5.V A-weak-mp-release-acquire ✅ core.md §4 *Weak memory*: message passing through a `Release` store of the flag and an `Acquire` load: a reader that sees the flag knows the data's store, so no path at two weak-memory deviations reads it unwritten
// MP as A-weak-mp-relaxed, the flag's store `Release` and its load `Acquire`: the load that reads the flag's store acquires what it carries, the writer's clock, so the reader's strand knows the store of `data` and may read nothing older (C++20 [intro.races] write-read coherence). Value 0 on every path.
//~ WEAK 2
//~ EVERY value 0
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let data = atomic(0);
        let flag = atomic(0);
        let seen = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&data, 1, Relaxed);
                atomic_store(&flag, 1, Release)
            } else {
                let f = atomic_load(&flag, Acquire);
                let d = atomic_load(&data, Relaxed);
                if f == 1 { if d == 0 { atomic_store(&seen, 1, Relaxed) } else { () } } else { () }
            }
        };
        atomic_load(&seen, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
