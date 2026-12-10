// corpus.md §5.W.1 A-fact-shift-lower-bound ✅ R-OverflowFact: a right shift of a value at least `8` by `2` is at least `2`, its operand's constant lower bound shifted by the amount's constant upper bound, so subtracting `1` from it is proved
// Clause 18 (decision 9590) gives `shr_proved(x, 2u8)` under `8 <= x` the lower bound `8 >> 2`, 2, and clause 17 the difference at least `1`. Values 1, 62 and 0: 63.
//~ OUTCOME value 63
fn quarter(x: u8) -> u8 {
    if 8u8 <= x { sub_proved(shr_proved(x, 2u8), 1u8) } else { 0u8 }
}
fn main() -> u8 { quarter(9u8) +% quarter(255u8) +% quarter(3u8) }
