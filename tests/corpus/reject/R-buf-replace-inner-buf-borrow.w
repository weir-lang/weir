// corpus.md §5.W.4 R-buf-replace-inner-buf-borrow ❌ R-Loan: a borrow into the storage of the `Buf` held in slot 0 of a `Buf<Buf<Int>>`, read after `buf_replace` moves that inner buffer out and its storage is freed
// `b` borrows element 0 and `r` an element of `*b`; `buf_replace` writes slot 0 of the outer element storage (`{[i]}`), ending the loan `b` holds and so `r`'s, taken through it. Before decision 5345 the replace ended nothing; run unchecked, `r` reads storage the destroyed inner buffer freed.
//~ ERROR R-Loan @18
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
fn main[a: Alloc, f: Free]() -> Int {
    let inner = buf_new<Int>[a]();
    buf_push<Int>[a](&mut inner, 7);
    let v = buf_new<Buf<Int>>[a]();
    buf_push<Buf<Int>>[a](&mut v, inner);
    let n = if 0usize < v.len {
        let b = buf_ref<Buf<Int>>(&v, 0usize);
        if 0usize < b.len {
            let r = buf_ref<Int>(b, 0usize);
            let e = buf_new<Int>[a]();
            let o = buf_replace<Buf<Int>>(&mut v, 0usize, e);
            destroy[f] o;
            *r
        } else { 0 }
    } else { 0 };
    destroy[f] v;
    n
}
