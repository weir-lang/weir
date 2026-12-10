// corpus.md §5.K.27 A-overflow-block-cond ✅ R-OverflowFact
// A condition written as a block `{ i < n }` pins the same fact as `i < n`, so `add_proved(i, 1u32)` is accepted; the result is 4.
//~ OUTCOME value 4
fn f(i: u32, n: u32) -> u32 {
    if { i < n } { add_proved(i, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 5u32)
}
