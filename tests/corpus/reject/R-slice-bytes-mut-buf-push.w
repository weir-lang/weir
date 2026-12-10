// corpus.md §5.Z.1 R-slice-bytes-mut-buf-push ❌ R-Escape: a `buf_push` that may move the slots while `slice_bytes_mut`'s view of them lives; write through the view after it (decision 4500)
// The view's origins are the slice's, which name `v`'s elements, so the push ends it; unchecked, the write goes through storage `realloc_raw` moved.
//~ ERROR R-Escape @10
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](1usize);
    buf_push<u8>[al](&mut v, 7u8);
    let w = slice_bytes_mut(buf_slice_mut_checked<u8>[p](&mut v, 0usize, 1usize));
    buf_push<u8>[al](&mut v, 8u8); byte_set[p](w, 0usize, 9u8);
    destroy[al] v;
    1
}
