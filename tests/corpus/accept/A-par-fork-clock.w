// corpus.md §5.K.19 A-par-fork-clock ✅ `x` is written after a first `par` and read by the branches of a second

// --- case ---
// a branch's clock starts from the parent's, so the reads are ordered after the write (data-race monitor). Outcome value 6. (executor mutation pass; kills `Hb::now` → `Default::default()` and `access`'s write-conflict `&&` → `||`)
//~ OUTCOME value 6
//~ EVERY value 6
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let c = atomic(0);
        let x = 1;
        par[th] i in 0..2 { let o = fetch_add(&c, x, SeqCst); () };
        x = 2;
        par[th] i in 0..2 { let o = fetch_add(&c, x, SeqCst); () };
        atomic_load(&c, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
