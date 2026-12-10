// corpus.md §5.V R-drops-alloc-retire ❌ R-DropRow: `f<T: portable drops {al}>` pushes its `T` into a `Buf<T>` it destroys, at a struct whose glue takes the `Alloc` itself (decision 7307)
// A `drops` bound's `Alloc` gives an instance only its `Free` (R-TypeBound clause 7, R-DropRow clause 14): `f` destroys `T`'s values with that `Free` alone, so `GA`'s glue, which takes the `Alloc`, is refused where it is instantiated. Static only: unchecked, the `Alloc` `f` holds is in scope where the `Buf`'s glue runs.
//~ ERROR R-DropRow @12
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn f<T: portable drops {al}>[al: Alloc](x: T) -> Int {
    let v = buf_with_capacity<T>[al](1usize);
    buf_push<T>[al](&mut v, x);
    destroy v;
    0
}
fn main[al: Alloc]() -> Int { f<GA>[al](GA { n: 1 }) }
