// corpus.md §5.V A-drops-alloc-buf-push ✅ R-DropRow: R-drops-alloc-buf-push with `GA`'s glue taking only a `Free` (decision 7307)
// A `drops` bound's `Alloc` gives the instance its `Free`, all the glue needs (R-TypeBound clause 7).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct GA: destruct { n: Int } drop[f: Free] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<GA>[al](1usize);
    buf_push<GA>[al](&mut v, GA { n: 1 });
    gf<Buf<GA>>[fr](v)
}
