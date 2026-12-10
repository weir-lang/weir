effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let n = 2;
        let a = atomic(0);
        let b = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                let o = fetch_add(&a, 1, SeqCst);
                let v = n;
                let o2 = fetch_add(&a, v, SeqCst);
                ()
            } else {
                let o = fetch_add(&b, 1, SeqCst);
                let v = n;
                let o2 = fetch_add(&b, v, SeqCst);
                ()
            }
        };
        atomic_load(&a, SeqCst) +% atomic_load(&b, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
