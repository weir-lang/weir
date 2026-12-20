// corpus.md §5.V A-weak-2-2w-relaxed ✅ core.md §4 *Weak memory*: 2+2W with `Relaxed` stores; `weir explore --weak` meets each cell ending with its first branch's store (value 1), a `store-order` choice putting a store before one its strand does not know
// 2+2W: branch 0 stores x = 1 then y = 2, branch 1 y = 1 then x = 2. Each cell ending at 1 orders the stores in a cycle with program order, which no interleaving runs; the last store, to a cell whose latest store its strand does not know, may take its place before that store (`store-order`): value 1.
//~ WEAK 1
//~ OUTCOME value 0
//~ OUTCOMES value 0 | value 1
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let y = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed);
                atomic_store(&y, 2, Relaxed)
            } else {
                atomic_store(&y, 1, Relaxed);
                atomic_store(&x, 2, Relaxed)
            }
        };
        if atomic_load(&x, SeqCst) == 1 { if atomic_load(&y, SeqCst) == 1 { 1 } else { 0 } } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
