// corpus.md §5.R.2 A-par-atomic-count ✅ Two branches of a `shared cross` handler's `finally` add their index to `c: Atomic[Int]` through `&c`; atomic updates are not writes in R-Par's sense, and the join orders them before the read

// Value 1 on every path.
//~ OUTCOME value 1
//~ EVERY value 1
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { let c = atomic(0); par[th] i in 0..2 { let o = fetch_add(&c, i, SeqCst); () }; if atomic_load(&c, SeqCst) == 1 { () } else { event("lost") } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() }; 1 }
