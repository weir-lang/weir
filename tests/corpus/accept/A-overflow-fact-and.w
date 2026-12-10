// corpus.md §5.W.1 A-overflow-fact-and ✅ R-OverflowFact
// The surface `&&` encoded as nested `if`s: both `i < n` and `j < n` hold in the then-branch, so `add_proved(i, 1u32)` is accepted and the result is 4.
//~ OUTCOME value 4
fn both(i: u32, j: u32, n: u32) -> u32 {
    if (if i < n { j < n } else { false }) { add_proved(i, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    both(3u32, 2u32, 5u32)
}
