// corpus.md §5.K.19 A-par-three-branches ✅ Three `par` branches add `i + 1` atomically; the join waits for every branch whatever the scheduler picks

// --- case ---
// Outcome value 6. (executor mutation pass; kills `reschedule`'s `&&` → `||`)
//~ OUTCOME value 6
//~ EVERY value 6
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() { let c = atomic(0); par[th] i in 0..3 { let o = fetch_add(&c, i +% 1, SeqCst); () }; atomic_load(&c, SeqCst) }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
