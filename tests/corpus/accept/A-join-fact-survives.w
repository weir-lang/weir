// corpus.md §5.K.28 A-join-fact-survives ✅ R-OverflowFact
// Both arms of the inner `if` keep `n < 5`, so the join keeps it and `add_proved(n, 1u32)` is accepted; the result is 4.
//~ OUTCOME value 4
fn f(n: u32, c: Bool) -> u32 {
    if n < 5u32 {
        let k = if c { 0u32 } else { 1u32 };
        add_proved(n, 1u32) +% k
    } else {
        0u32
    }
}
fn main() -> u32 {
    f(3u32, true)
}
