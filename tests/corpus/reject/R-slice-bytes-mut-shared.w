// corpus.md §5.Z.1 R-slice-bytes-mut-shared ❌ W-Type: `slice_bytes_mut` of a shared `&Slice[r] u8`: a writable view of bytes only lent for reading (decision 4500)
// The argument must be a `&mut Slice[r] u8`; unchecked, the run refuses the shared borrow as ill-formed.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](1usize); buf_push<u8>[al](&mut v, 7u8);
    let w = slice_bytes_mut(buf_slice_checked<u8>[p](&v, 0usize, 1usize));
    byte_set[p](w, 0usize, 9u8);
    destroy[al] v;
    1
}
