// corpus.md §5.V A-weak-corr-relaxed ✅ core.md §4 *Weak memory*: read-read coherence with `Relaxed` loads: a strand that read a store never reads an older one of that cell after it, so 1 then 0 never shows
// CoRR: branch 0 stores 1; branch 1 loads the cell twice. A load may read a store older than the latest, but none older than the latest its strand knows, and a strand knows every store it read (C++20 [intro.races] read-read coherence). Value 0 on every path at two weak-memory deviations.
//~ WEAK 2
//~ EVERY value 0
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let seen = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed)
            } else {
                let a = atomic_load(&x, Relaxed);
                let b = atomic_load(&x, Relaxed);
                if a == 1 { if b == 0 { atomic_store(&seen, 1, Relaxed) } else { () } } else { () }
            }
        };
        atomic_load(&seen, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
