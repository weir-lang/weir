// corpus.md §5.S.6 R-noalias-raw-byte-view ❌ R-Loan: an `&mut Slice` of `Buf` bytes 1 to 3 handed beside a closure writing byte 2 through another view (decision 7973)
// `a` views raw slots `1 .. 3` (`Slot::RawSlice`), read and written as bytes through `slice_bytes_mut`. Unchecked, `g` writes slot 2 through `a`, `f()` writes it through `wb`'s view of `b`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
fn wb[p: Panic](x: &mut Bytes) -> Unit { byte_set[p](x, 0usize, 2u8) }
fn g[p: Panic](a: &mut Slice[heap] u8, f: fn() -> Unit) -> Int { byte_set[p](slice_bytes_mut(a), 1usize, 1u8); f(); from<u8, Int>(byte_at[p](slice_bytes_mut(a), 1usize)) }
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<u8>[al](4usize);
    for i in 0..4 { buf_push<u8>[al](&mut v, 0u8) };
    let a = buf_slice_mut<u8>[p](&mut v, 1usize, 3usize);
    let b = buf_slice_mut<u8>[p](&mut v, 2usize, 3usize);
    let r = g[p](a, || -> Unit { wb[p](slice_bytes_mut(b)) });
    destroy[al] v;
    r
}
