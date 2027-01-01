// corpus.md §5.L.4 A-guard-element-read-in-guard ✅ R-guard-store-element-pop-after's neighbour
// The guard reads the element through its own borrow and stores only the value (decision 709).
//~ OUTCOME value 2
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref as buf_ref};
struct EP: forget { n: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = buf_with_capacity<EP>[al](2usize);
    buf_push<EP>[al](&mut b, EP { n: 1 });
    buf_push<EP>[al](&mut b, EP { n: 2 });
    let v = 0;
    with c = Catch {
        c.throw("x") on_abort { if 1usize < b.len { let e = buf_ref<EP>(&b, 1usize); v = e.n; () } else { () } };
    };
    let o = buf_pop<EP>(&mut b);
    destroy[fr] b;
    v
}
