// corpus.md §5.W.1 A-fact-quotient-bounds ✅ R-OverflowFact: a quotient of a value at least `0` by a divisor at least `k ≥ 1` lies between its constant bounds divided by the divisor's, and a remainder of such a value below its dividend's upper bounds too, so `s[Q / 2 - 1]`, `b[i / 2]` after a trapping division under `i < 64`, and `b[i % n]` under `i < 32` and `0 < n` are proved
// Clause 18 (decision 9591): `div_proved(Q, 2usize)` of the `const` 16 lies in `8..=8`, so `- 1` stays in range and indexes 16 slots (line 5); `div[p](i, 2usize)` under `i < 64` is at most 31 (line 7); `rem_proved(i, n)` under `0 < n` is below `n` (clause 17), which proves nothing of 32 slots, and at most `i` since `i >= 0`, which does (line 10). Values 4, 6 and 6: 16.
//~ OUTCOME value 16
const Q: usize = 16usize;
fn half(s: &Array[16] u64) -> u64 { array_get(s, sub_proved(div_proved(Q, 2usize), 1usize)) }
fn pair[p: Panic](b: &Array[32] u64, i: usize) -> u64 {
    if i < 64usize { array_get(b, div[p](i, 2usize)) } else { 0u64 }
}
fn wrap_rem(b: &Array[32] u64, i: usize, n: usize) -> u64 {
    if i < 32usize { if 0usize < n { array_get(b, rem_proved(i, n)) } else { 0u64 } } else { 0u64 }
}
fn main[p: Panic]() -> u64 {
    let s = array_repeat(4u64, 16usize);
    let b = array_repeat(6u64, 32usize);
    half(&s) +% pair[p](&b, 63usize) +% wrap_rem(&b, 31usize, 1000usize)
}
