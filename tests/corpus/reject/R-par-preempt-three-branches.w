// corpus.md §5.K.19 R-par-preempt-three-branches ❌ R-Linear

// --- case ---
// With three branches, branch 1 or 2 sees branch 0's transient store only when the scheduler preempts branch 0 between its stores, and then leaves a linear table unconsumed. Unchecked, linear monitor (on a preempted path). (executor mutation pass; kills `yield_point`'s `<` → `>`) Branch 1 or 2 sees the transient `1` only if the scheduler preempts branch 0 between its two stores; then a linear table is left unconsumed (R-Linear). Unchecked, the preempted path reaches the linear monitor.
//~ ERROR R-Linear @16
//~ UNCHECKED violation linear
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        let c = atomic(0);
        par[th] i in 0..3 {
            if i == 0 {
                atomic_store(&c, 1, SeqCst);
                atomic_store(&c, 0, SeqCst)
            } else if atomic_load(&c, SeqCst) == 1 {
                let t: Slots[Unit, once] = slots[al]();
                ()
            } else {
                ()
            }
        };
        atomic_load(&c, SeqCst)
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
