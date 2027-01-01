// corpus.md §5.W.1 R-rem-fact-divisor-unsigned-zero ❌ R-OverflowFact, R-EntryFact
// A-rem-fact-index without the `v.len == 0` test, `get` public so nothing is inferred: `rem_proved(h, v.len)` is refused (no fact makes the divisor nonzero), and its result gives no `i < v.len`, the divisor not being known positive. Unchecked, the empty buffer's `rem_proved` divides by zero and the `fact` monitor fires.
//~ ERROR R-OverflowFact @8
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::index as buf_get};
pub fn get(v: &Buf<u64>[_], h: usize) -> u64 {
    let i = rem_proved(h, v.len);
    buf_get<u64>(v, i)
}
fn main[Alloc: Alloc]() -> u64 {
    let v: Buf<u64>[_] = buf_with_capacity<u64>[Alloc](0usize);
    let x = get(&v, 9usize);
    destroy v;
    x
}
