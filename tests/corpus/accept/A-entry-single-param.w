// corpus.md §5.K.28 A-entry-single-param ✅ R-EntryFact
// A one-parameter `requires` names its own parameter, so `i < 10u32` is assumed at entry and `add_proved(i, 1u32)` is accepted; the result is 4.
//~ OUTCOME value 4
fn g(i: u32) -> u32 requires i < 10u32 {
    add_proved(i, 1u32)
}
fn main() -> u32 {
    g(3u32)
}
