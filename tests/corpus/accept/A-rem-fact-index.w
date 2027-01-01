// corpus.md §5.W.1 A-rem-fact-index ✅ R-OverflowFact, R-EntryFact: a remainder by a positive divisor is below it, so `h % v.len` indexes `v` (decision 2061)
// `v.len != 0` and `v.len >= 0` (its type's range) make the divisor positive, so the `let` of `rem_proved(h, v.len)` gives `i < v.len`, which `buf_get` requires; `h` is unsigned, so `0 <= i` too. 9 % 1 is 0: value 5.
//~ OUTCOME value 5
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn get(v: &Buf<u64>[_], h: usize) -> u64 {
    if v.len == 0usize { return 0u64 } else { () };
    let i = rem_proved(h, v.len);
    buf_get<u64>(v, i)
}
fn main[Alloc: Alloc]() -> u64 {
    let v: Buf<u64>[_] = buf_with_capacity<u64>[Alloc](0usize);
    buf_push<u64>[Alloc](&mut v, 5u64);
    let x = get(&v, 9usize);
    destroy v;
    x
}
//| fn get(v: &Buf<u64>, h: usize) -> u64 {
//|     if v.len() == 0usize { return 0u64 };
//|     let i = h % v.len();
//|     v[i]
//| }
//| fn main() -> u64 with Alloc {
//|     let v: Buf<u64> = Buf::new();
//|     v.push(5u64);
//|     let x = get(&v, 9usize);
//|     destroy v;
//|     x
//| }
