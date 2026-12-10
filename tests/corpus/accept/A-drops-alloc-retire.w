// corpus.md §5.V A-drops-alloc-retire ✅ R-DropRow: R-drops-alloc-retire with `GA`'s glue taking only a `Free` (decision 7307)
// `f` pushes its `T` into a `Buf<T>` and destroys the buffer with `al`: a `drops` bound's `Alloc` gives the instance its `Free`, all the glue needs (R-TypeBound clause 7).
//~ OUTCOME value 0
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct GA: destruct { n: Int } drop[f: Free] { () }
fn f<T: portable drops {al}>[al: Alloc](x: T) -> Int {
    let v = buf_with_capacity<T>[al](1usize);
    buf_push<T>[al](&mut v, x);
    destroy[al] v;
    0
}
fn main[al: Alloc]() -> Int { f<GA>[al](GA { n: 1 }) }
