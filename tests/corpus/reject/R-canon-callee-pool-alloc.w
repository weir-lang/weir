// corpus.md §5.W.17 R-canon-callee-pool-alloc ❌ R-DropRow: R-canon-callee-pool with a callee whose `drops {fr}` pool is the clause's `Free`, `T` fixed at a struct whose glue takes the row's `Alloc` (decision 7304)
// A pool's `Free` serving the `Alloc`'s region frees what the `Alloc` would, but `GA`'s glue takes the `Alloc` itself, which `gf` is not given: the trait row met with `gf`'s pool is `{Free}` (R-Canon clause 11). Unchecked, `ambient` fires where `gf`'s `destroy` runs `GA`'s glue with no `Alloc`.
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
effect Poke<Self_> { fallible op poke(x: Self_) -> Int row { Free, Alloc }; }
handler HP<T>[fr: Free, al: Alloc] for Poke<T> { fallible poke(x: T) { gf<T>[fr](x) } }
canon Poke<GA> = HP<GA>;
fn main[al: Alloc, fr: Free]() -> Int { with hc = canon Poke<GA>[fr, al] { hc.poke(GA { n: 1 }) } }
