// corpus.md §5.W.4 A-buf-region-param-free ✅ R-DropRow
// A function over region `r` destroys a `Buf<u8>[r]` with its `f: Free[r]`; callers pass an arena's `free` or the heap's (decision 552).
//~ OUTCOME value 0
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn churn<r: region>[a: Alloc[r], f: Free[r]](n: usize) -> Unit {
    let v = buf_with_capacity<u8>[a](n);
    buf_push<u8>[a](&mut v, 1u8);
    destroy v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a { churn[a.alloc, a.free](2usize) };
    churn[al, fr](2usize);
    0
}
