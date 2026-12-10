// corpus.md §5.W.20 R-lfm-epoch-store ❌ R-UnsafeScope: `&m.collector` lends the map's epoch words outside `unsafe`; an `Atomic` is written through `&`, and moving the epoch past a pinned thread lets a collect free a node it still reads (decisions 2280, 2282)
// A-lfm-get-across-remove-collect with the epoch stored ahead: unchecked, the pinned record no longer holds the epoch back from the node's stamp, the collect frees the node under `v`, and the second read is reported by the `raw` monitor.
//~ ERROR R-UnsafeScope @17
//~ UNCHECKED violation raw
use std::cmp::{Eq}; use std::cell::{CachePadded::get as cp_get}; use std::lockfree::{MapGuard, LfmEpoch, lfm_new, lfm_pin, lfm_get, lfm_insert, lfm_remove, lfm_collect};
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
                    let gone = lfm_remove<Int, Int>[e](g, 1u64, &one);
                    let c = cp_get<LfmEpoch<Int, Int>>(&m.collector); atomic_store(&c.epoch, 5u64, SeqCst);
                    let freed = lfm_collect<Int, Int>[fr](&m);
                    out = *v
                },
                None => (),
            }
        }
    });
    destroy[fr] m;
    out
}
