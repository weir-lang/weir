// corpus.md §5.K.28 A-assume-ne-infeasible ✅ R-OverflowFact
// `3u32 == 3u32` is true, so its else-branch (`3u32 != 3u32`) is unreachable and `add_proved(x, 1u32)` there needs no fact; the result is 0.
//~ OUTCOME value 0
fn f(x: u32) -> u32 {
    if 3u32 == 3u32 { 0u32 } else { add_proved(x, 1u32) }
}
fn main() -> u32 {
    f(5u32)
}
