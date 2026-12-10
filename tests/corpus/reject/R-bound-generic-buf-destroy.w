// corpus.md §5.J R-bound-generic-buf-destroy ❌ R-Residual: a generic `killb<T>` destroys a `Buf<T>`, and `rt`, running within `names only {Free} ground {heap, block, halt}`, calls `killb<D>`, `D`'s glue calling a row-less extern (decision 6845)
// `Buf<T>` holds its elements behind a raw pointer, so its drop row names no `T`; its glue destroys them all the same (`glue_of`'s reached type parameters). `killb` destroys values of `T` (R-TypeBound clause 9), so the call `killb<D>` in `rt` is charged `D`'s glue's ambient atoms `{foreign}`, which `rt`'s limit excludes (R-NoAmbient clause 3). Before, the summary named no `T` and the call was charged nothing. Unchecked, `effect-row` fires inside `rt` at the glue's extern call.
//~ ERROR R-Residual @10
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
extern "C" fn poke(a: Int) -> Int { a }
struct D: destruct { n: Int } drop { poke(self.n); () }
limit soft = names only {Free} ground {heap, block, halt};
fn killb<T>[fr: Free](v: Buf<T>) -> Unit { destroy[fr] v }
fn rt[fr: Free](v: Buf<D>) -> Int within soft { killb<D>[fr](v); 1 }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<D>[al](2usize);
    buf_push<D>[al](&mut v, D { n: 1 });
    rt[fr](v)
}
