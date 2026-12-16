// corpus.md §5.Z.1 R-slice-bytes-mut-shared ❌ W-Type: `byte_set` through a shared `&Slice u8` of a `Buf<u8>`: a write to bytes only lent for reading (decision 4500)
// The view must be a `&mut Slice u8`; unchecked, the run refuses the write through the shared view as ill-formed.
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](1usize); buf_push<u8>[al](&mut v, 7u8);
    let w = buf_slice_checked<u8>[p](&v, 0usize, 1usize);
    byte_set[p](w, 0usize, 9u8);
    destroy[al] v;
    1
}
