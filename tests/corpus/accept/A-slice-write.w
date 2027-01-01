// corpus.md §5.W.9 A-slice-write ✅ writing through a `&mut Slice` view of a `Buf`
// `fill` writes each element of the view through `slice_ref_mut`; the `Buf` sees the writes once the view ends.
//~ OUTCOME value 23
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::slice_mut as buf_slice_mut};
use std::slice::{index_mut as slice_ref_mut};
fn fill(s: &mut Slice Int, x: Int) -> Unit {
    let i = 0usize;
    loop {
        if i < s.len {
            let e = slice_ref_mut<Int>(&mut *s, i);
            *e = x;
            i = add_proved(i, 1usize);
        } else { break }
    }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    if 4usize <= v.len { fill(buf_slice_mut<Int>(&mut v, 1usize, 3usize), 9) } else { () };
    let r = if 3usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) +% buf_get<Int>(&v, 2usize) +% buf_get<Int>(&v, 3usize) } else { 0 };
    destroy[f] v;
    r
}
