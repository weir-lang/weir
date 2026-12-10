// corpus.md §5.W.4 R-buf-region-param-ambient-free ❌ R-DropRow
// Destroying a `Buf<u8>[r]` needs a `Free` serving `r`; the function has only `f: Free`, serving its ambient region, and no owner of `r` (decision 552). The destroy is in `release`: `churn`'s `a: Alloc[r]` would serve `r` (decision 637).
//~ ERROR R-DropRow @9
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
fn churn<r: region>[a: Alloc[r]](n: usize) -> Unit {
    release(buf_with_capacity<u8>[a](n))
}
fn release<r: region>(v: Buf<u8>[r]) -> Unit {
    destroy v
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { churn[a.alloc](2usize) };
    0
}
