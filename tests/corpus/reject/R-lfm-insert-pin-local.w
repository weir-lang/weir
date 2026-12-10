// corpus.md §5.W.20 R-lfm-insert-pin-local ❌ R-TypeBound: a map of `&Int` handed, inside a pin, a borrow of the pin callback's own local; a later pin reads it, after the local is gone
// `V: owned` on `lfm_insert` (decision 13032) refuses it at the insert. Unchecked, the read is of a local whose scope ended: the `borrow-liveness` monitor reports it.
//~ ERROR R-TypeBound @11
//~ UNCHECKED violation borrow-liveness
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert};
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let m = lfm_new<Int, &Int>[al](2usize);
    lfm_pin<Int, &Int>[al](&m, |g: &MapGuard<Int, &Int>| -> Unit {
        let x = 41;
        with e = IntKeys { let added = lfm_insert<Int, &Int>[al, e](g, 1u64, 1, &x); () }
    });
    let out = atomic(0);
    let one = 1;
    lfm_pin<Int, &Int>[al](&m, |g: &MapGuard<Int, &Int>| -> Unit {
        with e = IntKeys { match lfm_get<Int, &Int>[e](g, 1u64, &one) { Some(r) => atomic_store(&out, **r, SeqCst), None => () } }
    });
    destroy[fr] m;
    atomic_load(&out, SeqCst)
}
