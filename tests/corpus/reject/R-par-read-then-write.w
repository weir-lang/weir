// corpus.md §5.K.19 R-par-read-then-write ❌ R-Par

// --- case ---
// Branch 0 reads `x` and sets flag `f` (`Relaxed`); branch 1, seeing it set, reads and writes `x`: its write races with branch 0's earlier read, which branch 1's own read must not displace. Unchecked, data-race monitor. (executor mutation pass; kills `access`'s read-conflict `!=` → `==` and its read-retain `!=` → `==`) Branch 0 reads `x` and sets flag `f`; branch 1, seeing it set (`Relaxed`: no acquire), reads and writes `x`: the write races with branch 0's earlier read (R-Par; data-race monitor).
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let f = atomic(0);
        let x = 0;
        par[th] i in 0..2 {
            if i == 0 {
                let y = x;
                atomic_store(&f, 1, Relaxed)
            } else if atomic_load(&f, Relaxed) > 0 {
                x = x +% 1
            } else {
                ()
            }
        };
        x
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
