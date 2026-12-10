// corpus.md §5.K.33 R-residual-retire-glue-ambient ❌ R-Residual: a function whose limit excludes `block` pops a value out of a `Buf` and destroys it, and its drop glue calls an extern whose declared row is `{ block }` (decision 674)
// The glue runs at the `destroy`, so the `destroy` has the glue's ambient atoms as a call has its callee's (R-NoAmbient clause 3), as it has its divergence. The `Buf` is made and destroyed in `main`, so `rt` charges no `Alloc` or `Free` of its own. Unchecked, `effect-row` fires at the glue's extern call inside `rt` (`block`, which `spin` excludes).
//~ ERROR R-Residual @10
//~ UNCHECKED violation effect-row
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
extern "C" fn grab_c(a: Int) -> Int with { block } { a }
struct D: destruct {} drop { grab_c(1); () }
limit spin = names only {Signal} ground {diverge};
fn rt(v: &mut Buf<D>[_]) -> Int within spin {
    match buf_pop<D>(v) { Some(d) => { destroy d }, None => {} };
    1
}
fn main[al: Alloc]() -> Int {
    let v = buf_with_capacity<D>[al](1usize);
    buf_push<D>[al](&mut v, D {});
    let n = rt(&mut v);
    destroy v;
    n
}
