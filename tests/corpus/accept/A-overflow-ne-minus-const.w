// corpus.md §5.K.27 A-overflow-ne-minus-const ✅ R-OverflowFact
// Under `i < MAX`, `add_proved(i, 1u32)` is nonzero because `0 ≤ i` settles the `≠ 0` query on the divisor (the `k − c` offset in `entails_ne`), so `div_proved` accepts it and the result is 2.
//~ OUTCOME value 2
fn q(a: u32, i: u32) -> u32 {
    if i < 4294967295u32 { div_proved(a, add_proved(i, 1u32)) } else { 0u32 }
}
fn main() -> u32 {
    q(10u32, 4u32)
}
