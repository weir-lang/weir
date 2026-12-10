// corpus.md §5.W.1 A-overflow-fact-copy ✅ R-OverflowFact
// The fact `i < n` flows through `let j = i`: `add_proved(j, 1u32)` is accepted, and `f(3, 5)` is 4.
//~ OUTCOME value 4
fn f(i: u32, n: u32) -> u32 {
    if i < n { let j = i; add_proved(j, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 5u32)
}
