// corpus.md §5.Z.1 A-slice-bytes-mut-write ✅ R-Bytes: a `Buf<u8>`'s writing slice is a `&mut Slice u8`, a byte view that `put_str` and `copy_bytes` write, and the `Buf` reads the bytes back once the view ends (decisions 4500, 4501)
// Four zero bytes; `put_str` writes `hi` (104, 105) at 0 and `copy_bytes` copies 5, 6 over bytes 2..4. Value 104 + 105 + 5 + 6 = 220.
//~ OUTCOME value 220
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_checked as buf_slice_checked, Buf::slice_mut_checked as buf_slice_mut_checked};
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](4usize);
    for i in 0..4 { buf_push<u8>[al](&mut v, 0u8) };
    let src: Array[2] u8 = array_repeat(0u8, 2);
    byte_set[p](array_view_mut(&mut src), 0, 5u8);
    byte_set[p](array_view_mut(&mut src), 1, 6u8);
    let w = buf_slice_mut_checked<u8>[p](&mut v, 0usize, 4usize);
    let e = put_str[p](&mut *w, 0, "hi");
    copy_bytes[p](slice_mut[p](&mut *w, 2, 4), array_view(&src));
    let b = buf_slice_checked<u8>[p](&v, 0usize, 4usize);
    let s = from<u8, Int>(byte_at[p](b, 0usize)) +% from<u8, Int>(byte_at[p](b, 1usize)) +% from<u8, Int>(byte_at[p](b, 2usize)) +% from<u8, Int>(byte_at[p](b, 3usize));
    destroy[al] v;
    if e == 2usize { s } else { 0 }
}
