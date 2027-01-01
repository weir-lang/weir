// corpus.md §5.L.4 R-guard-store-element-pop-after ❌ R-Escape
// A guard stores a `buf_ref` of `b`'s element into the outer `r`, which is read after the `Catch` and a `buf_pop` of that slot: the guard's stores dropped the element node, made in the guard and owned by no one, so `r` kept no dependency on it (decision 709, found by its audit).
//~ ERROR R-Escape @18
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref as buf_ref};
struct EP: forget { n: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = buf_with_capacity<EP>[al](2usize);
    buf_push<EP>[al](&mut b, EP { n: 1 });
    buf_push<EP>[al](&mut b, EP { n: 2 });
    let z = EP { n: 0 };
    let r = &z;
    with c = Catch {
        c.throw("x") on_abort { if 1usize < b.len { r = buf_ref<EP>(&b, 1usize); () } else { () } };
    };
    let o = buf_pop<EP>(&mut b);
    let v = r.n;
    destroy[fr] b;
    v
}
