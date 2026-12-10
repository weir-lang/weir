// corpus.md §5.Z.1 R-slice-bytes-buf-push ❌ R-Escape: a `buf_push` that may move the slots while `slice_bytes`'s view of them lives; read through the view after it (decision 4041)
// The view's origins are the slice's, which name `v`'s elements, so the push ends it; unchecked, the read goes through storage `realloc_raw` moved.
//~ ERROR R-Escape @10
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](1usize);
    buf_push<u8>[al](&mut v, 7u8);
    let b = slice_bytes(buf_slice_checked<u8>[p](&v, 0usize, 1usize));
    buf_push<u8>[al](&mut v, 8u8); let x = byte_at[p](b, 0usize);
    destroy[al] v;
    from<u8, Int>(x)
}
