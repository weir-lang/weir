// corpus.md §5.J A-bound-generic-buf-destroy-row ✅ R-Residual: R-bound-generic-buf-destroy's neighbour: `D`'s glue calls an extern declaring the row `{ block }`, which `rt`'s limit admits (decision 6845)
// The call `killb<D>` is charged `D`'s glue's ambient atoms (R-NoAmbient clause 3), here `{block}`, within `names only {Free} ground {heap, block, halt}`.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
extern "C" fn grab(a: Int) -> Int with { block } { a }
struct D: destruct { n: Int } drop { grab(self.n); () }
limit soft = names only {Free} ground {heap, block, halt};
fn killb<T>[fr: Free](v: Buf<T>) -> Unit { destroy[fr] v }
fn rt[fr: Free](v: Buf<D>) -> Int within soft { killb<D>[fr](v); 1 }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<D>[al](2usize);
    buf_push<D>[al](&mut v, D { n: 1 });
    rt[fr](v)
}
