// corpus.md §5.Z.1 A-slice-bytes-view ✅ R-Bytes: `slice_bytes` views a `Buf<u8>`'s slots as a `&Bytes` that `bytes_len`, `byte_at` and `load_le` read (decision 4031)
// The buffer holds `a`, `b`, `c`, `d` (97..100): length 4, byte 2 is 99, and the little-endian word of the four is 0x64636261. Value 4 + 99 + (1684234849 % 1000) = 952.
//~ OUTCOME value 952
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](4usize);
    for i in 97..101 { buf_push<u8>[al](&mut v, wrap<Int, u8>(i)) };
    let s = buf_slice_checked<u8>[p](&v, 0usize, 4usize);
    let b = slice_bytes(s);
    let n = wrap<usize, Int>(bytes_len(b));
    let c = from<u8, Int>(byte_at[p](b, 2usize));
    let w = wrap<u32, Int>(load_le<u32>[p](b, 0usize));
    destroy[al] v;
    n +% c +% rem[p](w, 1000)
}
