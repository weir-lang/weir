// corpus.md §5.W.20 A-lfm-get-across-remove-collect ✅ R-UnsafeScope: a value `lfm_get` lends stays readable across a `lfm_remove` of its key and a `lfm_collect` while the thread is still pinned: the pin holds the epoch back, so the collect frees nothing until the pin ends (decision 2280)
// Inside the pin: 10 read, removed (true), 10 read again after a collect that freed 0. After it, nobody is pinned: three collects free the node, 1. 10 + 1000 + 10 + 0 + 100 = 1120.
//~ OUTCOME value 1120
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert, lfm_remove, lfm_collect};
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let m = lfm_new<Int, Int>[al](2usize);
    let one = 1;
    let out = 0;
    lfm_pin<Int, Int>[al](&m, |g: &MapGuard<Int, Int>| -> Unit {
        with e = IntKeys {
            let added = lfm_insert<Int, Int>[al, e](g, 1u64, 1, 10);
            match lfm_get<Int, Int>[e](g, 1u64, &one) {
                Some(v) => {
                    let before = *v;
                    let gone = lfm_remove<Int, Int>[e](g, 1u64, &one);
                    let freed = lfm_collect<Int, Int>[fr](&m);
                    out = before +% (if gone { 1000 } else { 0 }) +% *v +% wrap<usize, Int>(freed) *% 10000
                },
                None => (),
            }
        }
    });
    let later = lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m);
    destroy[fr] m;
    out +% wrap<usize, Int>(later) *% 100
}
