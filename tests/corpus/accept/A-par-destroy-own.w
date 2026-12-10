// corpus.md §5.K.18 A-par-destroy-own ✅ R-par-destroy-shared's neighbour

// Each branch destroys an `Atomic` it declares itself; the shared `out` is only stored to atomically. Value 1.
//~ OUTCOME value 1
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() { let out = atomic(0); par[th] i in 0..2 { let ready = atomic(false); destroy ready; atomic_store(&out, 1, SeqCst) }; atomic_load(&out, SeqCst) }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
