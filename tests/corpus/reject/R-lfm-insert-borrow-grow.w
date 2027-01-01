// corpus.md §5.W.20 R-lfm-insert-borrow-grow ❌ R-TypeBound: `lfm_insert` stores its value in a node behind the guard's `&`, where no caller learns what it borrows, so `V` is `owned`; a map of `&Int` handed a borrow of a `Buf`'s element, which 40 pushes then move, is refused at the insert
// The map's `unsafe` code states its obligation by the bound (R-UnsafeScope clause 4; decision 13032), as `crossbeam-skiplist` asks `'static` of what it inserts: a removed entry is destroyed by whichever thread collects, at a time no scope bounds. Unchecked, the later read goes through the moved allocation: the `raw` monitor reports it.
//~ ERROR R-TypeBound @13
//~ UNCHECKED violation raw
use std::cmp::{Eq}; use std::lockfree::{MapGuard, lfm_new, lfm_pin, lfm_get, lfm_insert};
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
handler IntKeys for Eq<Int> { tail eq(a: &Int, b: &Int) { *a == *b } }
fn main[al: Alloc, fr: Free, pa: Panic]() -> Int {
    let xs: Buf<Int>[_] = buf_new<Int>[al]();
    buf_push<Int>[al](&mut xs, 41);
    let m = lfm_new<Int, &Int>[al](2usize);
    lfm_pin<Int, &Int>[al](&m, |g: &MapGuard<Int, &Int>| -> Unit {
        with e = IntKeys { let added = lfm_insert<Int, &Int>[al, e](g, 1u64, 1, buf_at<Int>[pa](&xs, 0usize)); () }
    });
    let k = 0;
    loop { if k < 40 { buf_push<Int>[al](&mut xs, k); k = add[pa](k, 1); } else { break } };
    let out = atomic(0);
    let one = 1;
    lfm_pin<Int, &Int>[al](&m, |g: &MapGuard<Int, &Int>| -> Unit {
        with e = IntKeys { match lfm_get<Int, &Int>[e](g, 1u64, &one) { Some(r) => atomic_store(&out, **r, SeqCst), None => () } }
    });
    destroy[fr] m;
    destroy xs;
    atomic_load(&out, SeqCst)
}
