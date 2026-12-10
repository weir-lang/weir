// corpus.md §5.W.4 A-buf-arena-generic-drops ✅ R-DropRow
// A generic destroy of `T = Buf<u8>[a]` with the heap `Free` as its `drops` pool: the glue's `Free[home]` is `a`'s, which its owner serves where the pool does not (decision 552).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
fn kill<T: drops {f}>[f: Free](x: T) -> Unit { destroy[f] x }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<u8>[a.alloc](4usize);
        kill<Buf<u8>[a]>[fr](v);
    };
    0
}
