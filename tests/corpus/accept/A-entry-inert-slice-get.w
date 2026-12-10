// corpus.md §5.W.3 A-entry-inert-slice-get ✅ R-EntryFact: `slice_replace(&mut *out, i, slice_get(&*out, i) +% 1u8)` under the loop's `i < out.len`
// The assigned value calls `slice_get`, whose parameters are a shared slice and an index: its footprint writes nothing and it takes no capability, so evaluating the arguments changes no term and `i < out.len` stands for `i < s.len` (decision 444 gap (i)). Value 8.
//~ OUTCOME value 8
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get as buf_get, Buf::slice_mut as buf_slice_mut};
use std::slice::{get as slice_get, replace_at as slice_replace};
fn bump(out: &mut Slice[_] u8) -> Unit {
    let i = 0usize;
    loop {
        if i < out.len {
            slice_replace<u8>(&mut *out, i, slice_get<u8>(&*out, i) +% 1u8);
            i = add_proved(i, 1usize);
        } else { break }
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<u8>[a](4usize);
    buf_push<u8>[a](&mut b, 1u8);
    buf_push<u8>[a](&mut b, 1u8);
    buf_push<u8>[a](&mut b, 1u8);
    buf_push<u8>[a](&mut b, 1u8);
    let r = if 4usize <= b.len {
        bump(buf_slice_mut<u8>(&mut b, 0usize, 4usize));
        from<u8, Int>(buf_get<u8>(&b, 0usize)) +% from<u8, Int>(buf_get<u8>(&b, 1usize))
            +% from<u8, Int>(buf_get<u8>(&b, 2usize)) +% from<u8, Int>(buf_get<u8>(&b, 3usize))
    } else { 0 };
    destroy[f] b;
    r
}
//| fn bump(out: &mut Slice<u8>) {
//|     for i in 0usize..out.len { out[i] = out[i] +% 1u8 }
//| }
