// corpus.md §5.W.4 R-buf-elem-helper-field-path ❌ R-Loan: a borrow into the inner buffer of `c.v`'s slot 0, read after a helper handed `&mut c` replaces that slot through a callee writing everything of `c.v`
// `reset`'s footprint is `{v}`, a path of fields whose type holds element storage, which covers that storage (R-Footprint clauses 6, 8), so its activation ends the element loans of `c.v`. Before decision 5345 a field path met no element range; run unchecked, `r` reads storage the destroyed inner buffer freed.
//~ ERROR R-Loan @25
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut};
struct Cells: destruct { v: Buf<Buf<Int>>, n: usize }
fn swap_in[a: Alloc, f: Free](v: &mut Buf<Buf<Int>>) -> Unit {
    if 0usize < v.len {
        let e = buf_mut<Buf<Int>>(v, 0usize);
        let old = replace(e, buf_new<Int>[a]());
        destroy[f] old
    } else { () }
}
fn reset[a: Alloc, f: Free](c: &mut Cells) -> Unit { swap_in[a, f](&mut c.v) }
fn main[a: Alloc, f: Free]() -> Int {
    let inner = buf_new<Int>[a]();
    buf_push<Int>[a](&mut inner, 7);
    let c = Cells { v: buf_new<Buf<Int>>[a](), n: 0usize };
    buf_push<Buf<Int>>[a](&mut c.v, inner);
    let n = if 0usize < c.v.len {
        let b = buf_ref<Buf<Int>>(&c.v, 0usize);
        if 0usize < b.len {
            let r = buf_ref<Int>(b, 0usize);
            reset[a, f](&mut c);
            *r
        } else { 0 }
    } else { 0 };
    destroy[f] c;
    n
}
