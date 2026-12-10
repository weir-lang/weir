// corpus.md §5.W.4 A-buf-arena-explicit-owner-free ✅ R-Home
// `destroy[a.free] v` hands the glue of an arena-homed `Buf` the `Free` serving its home (decision 552).
//~ OUTCOME value 0
use std::buf::{Buf::with_capacity as buf_with_capacity};
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        destroy[a.free] v;
    };
    0
}
