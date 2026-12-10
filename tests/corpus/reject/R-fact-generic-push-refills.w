// corpus.md §5.W.1 R-fact-generic-push-refills ❌ R-EntryFact: a call that writes `len` through its `&mut` argument forgets `len < cap` though the argument is lent only during it
// The second `buf_push` is lent `&mut b` only during the call (decision 1030), but its footprint writes `len` (R-Footprint), so the test's `b.len < b.cap` dies there. Run unchecked with capacity 2, the second push fills the buffer and `buf_push_within_capacity` is entered with `v.len` = `v.cap` = 2.
//~ ERROR R-EntryFact @15
//~ UNCHECKED violation fact
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::push_within_capacity as buf_push_within_capacity};
fn fill<T>[al: Alloc](n: usize) -> Buf<Option<T>>[_] {
    let b: Buf<Option<T>>[_] = buf_with_capacity<Option<T>>[al](n);
    buf_push<Option<T>>[al](&mut b, None<T>()) on_abort {
        destroy b;
    };
    if b.len < b.cap {
        buf_push<Option<T>>[al](&mut b, None<T>()) on_abort {
            destroy b;
        };
        buf_push_within_capacity<Option<T>>(&mut b, None<T>())
    } else { () };
    b
}
fn main[al: Alloc]() -> usize {
    let b = fill<Int>[al](2usize);
    let n = b.len;
    destroy b;
    n
}
//| fn fill<T>(n: usize) -> Buf<Option<T>> with Alloc {
//|     let b: Buf<Option<T>> = Buf::with_capacity(n);
//|     b.push(None);
//|     if b.len < b.cap {
//|         b.push(None);
//|         buf_push_within_capacity(&mut b, None)
//|     };
//|     b
//| }
//| fn main() -> usize with Alloc {
//|     let b: Buf<Option<Int>> = fill(2usize);
//|     b.len
//| }
