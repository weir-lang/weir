// corpus.md §5.V A-weak-seqlock-fenced ✅ core.md §4 *Weak memory*: a seqlock with Boehm's fences, data in `Relaxed` atomics, never validates a torn snapshot under `weir explore --weak`: the reader's acquire fence makes it know the writer's odd version once it read data written after it
// Seqlock [from Boehm, MSPC 2012]: the writer stores version 1, `fence(Release)`, both data cells, version 2 with `Release`; the reader loads the version (`Acquire`), both cells, `fence(Acquire)`, the version again, and validates when the two are equal and even. Reading a cell written after the fence makes the acquire fence acquire the writer's clock at it, so the second load reads version 1 or later. Value 1 for a validated torn snapshot: never.
//~ WEAK 2
//~ EVERY value 0
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let s = atomic(0);
        let a = atomic(0);
        let b = atomic(0);
        let torn = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&s, 1, Relaxed);
                fence(Release);
                atomic_store(&a, 1, Relaxed);
                atomic_store(&b, 1, Relaxed);
                atomic_store(&s, 2, Release)
            } else {
                let v1 = atomic_load(&s, Acquire);
                let x = atomic_load(&a, Relaxed);
                let y = atomic_load(&b, Relaxed);
                fence(Acquire);
                let v2 = atomic_load(&s, Relaxed);
                if v1 == v2 { if v1 == 1 { () } else { if x == y { () } else { atomic_store(&torn, 1, Relaxed) } } } else { () }
            }
        };
        atomic_load(&torn, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
