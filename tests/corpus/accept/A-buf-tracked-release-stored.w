// corpus.md §5.W.4 A-buf-tracked-release-stored ✅ R-DropRow
// Releasing a tracked arena with `destroy[fr] a` runs the glue of a `Buf` stored in it with `alloc_ref`: its `Free[home]` is the released region's, which the owner frees, not `fr` (decisions 552, 582).
//~ OUTCOME value 0
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn main[al: Alloc, fr: Free]() -> Int {
    let a = tracked_arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        buf_push<u8>[a.alloc](&mut v, 3u8);
        let r = alloc_ref(a, v);
        ()
    };
    destroy[fr] a;
    0
}
