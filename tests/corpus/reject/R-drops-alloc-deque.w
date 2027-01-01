// corpus.md §5.V R-drops-alloc-deque ❌ R-DropRow: a std `Deque<GA>` destroyed by `gf`, whose pool is a `Free`, at a struct whose glue takes the `Alloc` itself (decision 7307)
// A `drops` bound's `Alloc` gives an instance only its `Free` (R-TypeBound clause 7, R-DropRow clause 14): the `Deque`'s glue destroys its elements with its `Free` alone, so `GA`'s glue, which takes the `Alloc`, is refused at a push, which may destroy one, and not at `with_capacity`, which has none. Unchecked, `ambient` fires where the `Deque`'s glue, run by `gf`, destroys `GA`.
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
use std::deque::{Deque, Deque::with_capacity as dq_with_capacity, Deque::push_back as dq_push};
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let d = dq_with_capacity<GA>[al](2usize);
    dq_push<GA>[al](&mut d, GA { n: 1 });
    gf<Deque<GA>>[fr](d)
}
