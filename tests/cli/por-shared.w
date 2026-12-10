effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let a = atomic(0);
        par[th] i in 0..2 {
            let o = fetch_add(&a, 1, SeqCst);
            let o2 = fetch_add(&a, 1, SeqCst);
            ()
        };
        atomic_load(&a, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
