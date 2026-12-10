// corpus.md §5.W.1 R-fact-shift-lower-too-small ❌ R-OverflowFact: a right shift of a value at least `3` by `2` is at least `0` only, so subtracting `1` from it is unproved
// A-fact-shift-lower-bound under `3 <= x`: clause 18's lower bound `3 >> 2` is 0 (decision 9590). Unchecked, `3 >> 2` is 0 and `0 - 1` fires `fact`.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn quarter(x: u8) -> u8 {
    if 3u8 <= x { sub_proved(shr_proved(x, 2u8), 1u8) } else { 0u8 }
}
fn main() -> u8 { quarter(3u8) }
