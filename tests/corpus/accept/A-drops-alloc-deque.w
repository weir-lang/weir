// corpus.md §5.V A-drops-alloc-deque ✅ R-DropRow: R-drops-alloc-deque with `GA`'s glue taking only a `Free` (decision 7307)
// A `drops` bound's `Alloc` gives the instance its `Free`, all the glue needs (R-TypeBound clause 7).
//~ OUTCOME value 0
use std::deque::{Deque, Deque::with_capacity as dq_with_capacity, Deque::push_back as dq_push};
struct GA: destruct { n: Int } drop[f: Free] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let d = dq_with_capacity<GA>[al](2usize);
    dq_push<GA>[al](&mut d, GA { n: 1 });
    gf<Deque<GA>>[fr](d)
}
