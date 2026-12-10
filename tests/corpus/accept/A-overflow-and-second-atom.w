// corpus.md §5.K.27 A-overflow-and-second-atom ✅ R-OverflowFact
// The second conjunct `j < n` of `i < n && j < n` gives the fact `j < n`, so `add_proved(j, 1u32)` is accepted; f(3, 2, 5) returns 3.
//~ OUTCOME value 3
fn f(i: u32, j: u32, n: u32) -> u32 {
    if (if i < n { j < n } else { false }) { add_proved(j, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32, 2u32, 5u32)
}
