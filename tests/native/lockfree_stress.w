// Decision 2280: the prelude's `LockFreeMap` core under contention. Four branches each pin 1000
// times: each pin inserts its own key `k` (value `2k`) into an 8-bucket map, reads the next
// branch's key of the same round (counting a value that is not twice its key as bad), and every
// other round removes `k`; after each pin the branch collects. Then three collects with nobody
// pinned free every removed node (2000 in all), a pin finds the 2000 kept keys, and the drop
// frees the rest: `freed * 10000 + found * 10 + bad` is 20020000.
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert, lfm_remove, lfm_collect};
effect E { tail op run() -> Int; }
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let m = lfm_new<Int, Int>[al](8usize);
        let bad = atomic(0);
        let freed = atomic(0usize);
        par[th] i in 0..4 {
            let j: Int = 0;
            let even = true;
            loop {
                if j == 1000 { break } else { () };
                let k = i *% 10000 +% j;
                let o = (i +% 1) *% 10000 +% j;
                lfm_pin<Int, Int>[al](&m, |g: &MapGuard<Int, Int>[heap]| -> Unit {
                    with e = IntKeys {
                        let added = lfm_insert<Int, Int>[al, e](g, wrap<Int, u64>(k), k, k *% 2);
                        match lfm_get<Int, Int>[e](g, wrap<Int, u64>(o), &o) {
                            Some(v) => if *v == o *% 2 { () } else { fetch_add(&bad, 1, SeqCst); () },
                            None => (),
                        };
                        if even { let gone = lfm_remove<Int, Int>[e](g, wrap<Int, u64>(k), &k); () } else { () }
                    }
                });
                let n = lfm_collect<Int, Int>[fr](&m);
                fetch_add(&freed, n, SeqCst);
                even = if even { false } else { true };
                j = j +% 1
            }
        };
        let n = lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m);
        fetch_add(&freed, n, SeqCst);
        let found = 0;
        lfm_pin<Int, Int>[al](&m, |g: &MapGuard<Int, Int>[heap]| -> Unit {
            with e = IntKeys {
                let i = 0;
                loop {
                    if i == 40000 { break } else { () };
                    match lfm_get<Int, Int>[e](g, wrap<Int, u64>(i), &i) {
                        Some(v) => { found = found +% 1; () },
                        None => (),
                    };
                    i = i +% 1
                }
            }
        });
        destroy[fr] m;
        wrap<usize, Int>(atomic_load(&freed, SeqCst)) *% 10000 +% found *% 10 +% atomic_load(&bad, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
