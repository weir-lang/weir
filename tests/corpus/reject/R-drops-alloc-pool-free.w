// corpus.md §5.V R-drops-alloc-pool-free ❌ R-DropRow: `f<T: drops {al}>` hands its `T` to `gf`, whose pool is a `Free` serving `al`'s region, at a struct whose glue takes the `Alloc` itself (decision 7307)
// A `drops` bound's `Alloc` gives an instance only its `Free` (R-TypeBound clause 7, R-DropRow clause 14): what holds `T`'s values may reclaim them with `free` alone, as `gf`'s pool does, so `GA`'s glue, which takes the `Alloc`, is refused where it is instantiated. Unchecked, `ambient` fires where `gf` destroys `GA`.
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn f<T: drops {al}>[al: Alloc, fr: Free](x: T) -> Int { gf<T>[fr](x) }
fn main[al: Alloc, fr: Free]() -> Int { f<GA>[al, fr](GA { n: 1 }) }
