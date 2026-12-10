// corpus.md §5.W.4 A-glue-pool-heap-free-scope ✅ R-DropRow clause 9: `destroy[a.free] w` gives its heap-homed `Buf`'s `Free[heap]` the `fr` in scope, since the arena's `free` serves another region
// The neighbour of A-glue-pool-arena-owner-free. Was R-DropRow while `caps` replaced lexical lookup for a type with no destructor of its own (decision 1120); `caps` now come first and scope after (decision 2160).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct W: destruct { b: Buf<u8>[home] }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let w = W { b: buf_with_capacity<u8>[al](2usize) };
    destroy[a.free] w;
    0
}
