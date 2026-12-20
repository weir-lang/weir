// corpus.md §5.V A-weak-2-2w-seqcst ✅ core.md §4 *Weak memory*: 2+2W with `SeqCst` stores never leaves both cells at their first branch's store: a `SeqCst` store goes last in its cell's order
// 2+2W as A-weak-2-2w-relaxed with `SeqCst` stores: they take their places in the cells' orders as the interleaving runs them, which no order of the four makes cyclic. Value 0 on every path at two weak-memory deviations.
//~ WEAK 2
//~ EVERY value 0
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let y = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, SeqCst);
                atomic_store(&y, 2, SeqCst)
            } else {
                atomic_store(&y, 1, SeqCst);
                atomic_store(&x, 2, SeqCst)
            }
        };
        if atomic_load(&x, SeqCst) == 1 { if atomic_load(&y, SeqCst) == 1 { 1 } else { 0 } } else { 0 }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
