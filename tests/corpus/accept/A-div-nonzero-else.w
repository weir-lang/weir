// corpus.md §5.W.1 A-div-nonzero-else ✅ R-OverflowFact
// `div_proved` in the `else` branch of `count == 0u32` has the fact `count != 0`, so the checker accepts it and the quotient is 3.
//~ OUTCOME value 3
fn avg(total: u32, count: u32) -> u32 {
    if count == 0u32 { 0u32 } else { div_proved(total, count) }
}
fn main() -> u32 {
    avg(10u32, 3u32)
}
