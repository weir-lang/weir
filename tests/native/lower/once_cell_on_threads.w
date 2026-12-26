// Decision 1980:
// Replaces tests/native.rs `once_cell_on_threads`.
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, f: Free] for E shared cross {
    tail run() {
        let c = once_new<Int>[al]();
        let wins = atomic(0);
        let bad = atomic(0);
        par[th] i in 0..8 {
            let j: Int = 0;
            loop {
                if j == 2000 { break } else { () };
                match once_try_set<Int>(&c, 7) { Ok(_) => { fetch_add(&wins, 1, SeqCst); () }, Err(_) => () };
                match once_get<Int>(&c) { Some(x) => if *x == 7 { () } else { fetch_add(&bad, 1, SeqCst); () }, None => () };
                j = j +% 1
            }
        };
        destroy[f] c;
        atomic_load(&wins, SeqCst) *% 10 +% atomic_load(&bad, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, f: Free]() -> Int { with c = C[th, al, f] { c.run() } }

//> outcome: value 10
//> trace:
