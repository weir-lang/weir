// corpus.md §5.V R-drops-alloc-buf-push ❌ R-DropRow: `buf_push<GA>`, its `Buf` then destroyed by `gf`, whose pool is a `Free`, at a struct whose glue takes the `Alloc` itself (decision 7307)
// A `drops` bound's `Alloc` gives an instance only its `Free` (R-TypeBound clause 7, R-DropRow clause 14): `Buf`'s glue destroys its elements with its `Free` alone, as when `gf` destroys the `Buf` with its pool, so `GA`'s glue, which takes the `Alloc`, is refused where it is instantiated. Unchecked, `ambient` fires where `Buf`'s glue, run by `gf`, destroys `GA`.
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn gf<U: drops {fr}>[fr: Free](x: U) -> Int { destroy x; 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<GA>[al](1usize);
    buf_push<GA>[al](&mut v, GA { n: 1 });
    gf<Buf<GA>>[fr](v)
}
