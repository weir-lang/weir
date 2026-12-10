// corpus.md §5.K.19 R-par-whole-write-field-read ❌ R-Par: one `par` branch assigns the shared struct local `x` whole while the other reads its field `x.a` through a borrow (decision 2281)
// Unchecked, data-race monitor: the assignment writes the slot and each field of the value it holds and then of the one it stores, so the field read through `r` and the whole write are one location. Before decision 2281 the monitor recorded the assignment on the local's slot alone, and every path ended in an outcome.
//~ ERROR R-Par @13
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
struct S: forget { a: Int, b: Int }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = S { a: 1, b: 2 };
        let out = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                x = S { a: 5, b: 6 }
            } else {
                let r = &x;
                fetch_add(&out, (*r).a, SeqCst);
                ()
            }
        };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
