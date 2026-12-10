// corpus.md §5.W.4 A-buf-arena-explicit-heap-free ✅ R-DropRow clause 9: `destroy[fr] v` hands the glue of a `Buf` homed in arena `a` no capability serving another region: the heap `Free` is skipped, and the arena owner's `free` serves its `Free[home]`
// Was R-Home while `caps` went positionally to the outermost destructor (decision 552); every capability a destruction needs is now the first of `caps` serving its region, then the innermost in scope, then a region owner's `free` (decision 2160).
//~ OUTCOME value 0
use std::buf::{Buf::with_capacity as buf_with_capacity};
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        destroy[fr] v;
    };
    0
}
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     with a {
//|         let v: Buf<u8> = Buf::with_capacity(4);
//|         destroy[Free] v;
//|     };
//|     destroy a;
//|     0
//| }
