// corpus.md §5.K.30 A-fact-field-slice-len-kept ✅ R-OverflowFact: a `len` fact read through one `&Slice` survives a `destroy` (code that may write through borrows)
// kills src/check/facts.rs:595:24 `+=` -> `-=`, 601:25 `|=` -> `&=`, 601:35 `>` -> `<`: one borrow is not a slice of a slice, so the `len` fact stays.
//~ OUTCOME value 2
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
struct V: forget copy { len: u32, cap: u32 }
fn g[f: Free](s: &Slice[_] Int, b: Buf<Int>) -> usize {
    if s.len < 5usize {
        destroy[f] b;
        add_proved(s.len, 1usize)
    } else { destroy[f] b; 0usize }
}
fn main[a: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 0);
    if 1usize <= v.len { () } else { destroy[f] v; return 0usize };
    let r = buf_slice<Int>(&v, 0usize, 1usize);
    let b = buf_with_capacity<Int>[a](1usize);
    let out = g[f](r, b);
    destroy[f] v;
    out
}
