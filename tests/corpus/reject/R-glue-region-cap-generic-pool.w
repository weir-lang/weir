// corpus.md §5.K.40 R-glue-region-cap-generic-pool ❌ R-DropRow: a generic destroy of `Buf<u8>[r]` whose `drops` pool holds only the ambient `Free`, which does not serve `r`
// `kill`'s `T: drops {f}` is given `f`, which serves `churn`'s ambient region; `Buf`'s glue takes `Free[home]`, here `Free[r]`, and no owner of `r` is in scope. Only the glue's own check reports it: `r` is not among the row's frees (decision 552). (kills `src/check/mod.rs:1210:39: replace match guard self.glue_serves(g, p).is_none() with true in Checker<'p>::check_targ_drops`)
//~ ERROR R-DropRow @8
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
fn kill<T: drops {f}>[f: Free](x: T) -> Unit { destroy[f] x }
fn churn<r: region>[a: Alloc[r], f: Free](n: usize) -> Unit {
    let v = buf_with_capacity<u8>[a](n);
    kill<Buf<u8>[r]>[f](v)
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a { churn[a.alloc, fr](2usize) };
    0
}
