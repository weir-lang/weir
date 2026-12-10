// corpus.md §5.W.20 R-lfm-get-outlives-pin ❌ W-ClosureBorrow: the value `lfm_get` lends depends on the guard (`-> Option<&{g} V>`), the pin's local, so the pin's callback cannot store it outside its locals (decision 2280)
// Unchecked, the borrow outlives the pin: the key is removed, three collects with nobody pinned free its node, and the read goes through the freed slot: the `raw` monitor reports it.
//~ ERROR W-ClosureBorrow @12
//~ UNCHECKED violation raw
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert, lfm_remove, lfm_collect};
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
fn main[al: Alloc, fr: Free]() -> Int {
    let m = lfm_new<Int, Int>[al](2usize);
    let one = 1;
    let out: Option<&Int> = None<&Int>;
    lfm_pin<Int, Int>[al](&m, |g: &MapGuard<Int, Int>| -> Unit {
        with e = IntKeys { let added = lfm_insert<Int, Int>[al, e](g, 1u64, 1, 10); out = lfm_get<Int, Int>[e](g, 1u64, &one); let gone = lfm_remove<Int, Int>[e](g, 1u64, &one); () }
    });
    let n = lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m) +% lfm_collect<Int, Int>[fr](&m);
    let v = match out { Some(x) => *x, None => 0 };
    destroy[fr] m;
    v
}
