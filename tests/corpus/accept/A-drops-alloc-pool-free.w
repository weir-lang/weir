// corpus.md §5.V A-drops-alloc-pool-free ✅ R-DropRow: R-drops-alloc-pool-free with `GA`'s glue taking only a `Free` (decision 7307)
// A `drops` bound's `Alloc` gives the instance its `Free`, all the glue needs (R-TypeBound clause 7).
//~ OUTCOME value 0
struct GA: destruct { n: Int } drop[f: Free] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn f<T: drops {al}>[al: Alloc, fr: Free](x: T) -> Int { gf<T>[fr](x) }
fn main[al: Alloc, fr: Free]() -> Int { f<GA>[al, fr](GA { n: 1 }) }
