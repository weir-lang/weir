// corpus.md §5.W.4 A-buf-tracked-owner-free ✅ R-DropRow
// A `Buf` homed in a tracked arena, destroyed inside its `with` and released with it, frees through the owner; the release's heap `Free` serves no glue here (decision 552).
//~ OUTCOME value 0
use std::buf::{Buf::with_capacity as buf_with_capacity};
fn main[al: Alloc, fr: Free]() -> Int {
    let a = tracked_arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        destroy v;
    };
    destroy[fr] a;
    0
}
