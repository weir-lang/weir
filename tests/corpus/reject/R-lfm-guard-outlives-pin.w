// corpus.md §5.W.20 R-lfm-guard-outlives-pin ❌ W-ClosureBorrow: the pin's callback is lent `&MapGuard`, a borrow of the pin's local, and cannot store it outside its locals: a guard is the proof of a pin, and every reading function takes one (decision 2280)
// Unchecked, the guard outlives its pin, which ended `lfm_pin`'s local it borrows: the first read through it (`lfm_find`, under `lfm_get`, reads `g.map`) is reported by the `borrow-liveness` monitor. Past that, its record is unpinned, so collects would free a node the read lends.
//~ ERROR W-ClosureBorrow @12
//~ UNCHECKED violation borrow-liveness
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert, lfm_remove, lfm_collect};
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let m = lfm_new<Int, Int>[al](2usize);
    let one = 1;
    let kept: Option<&MapGuard<Int, Int>> = None<&MapGuard<Int, Int>>;
    lfm_pin<Int, Int>[al](&m, |g: &MapGuard<Int, Int>| -> Unit {
        with e = IntKeys { let added = lfm_insert<Int, Int>[al, e](g, 1u64, 1, 10); kept = Some<&MapGuard<Int, Int>>(g); () }
    });
    let v = match kept {
        Some(g) => {
            with e = IntKeys {
                match lfm_get<Int, Int>[e](g, 1u64, &one) {
                    Some(x) => {
                        let gone = lfm_remove<Int, Int>[e](g, 1u64, &one);
                        let n = lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m);
                        *x
                    },
                    None => 0,
                }
            }
        },
        None => 0,
    };
    destroy[fr] m;
    v
}
