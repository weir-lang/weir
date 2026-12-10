// corpus.md §5.W.15 R-shift-amount-wide-unbounded ❌ R-OverflowFact: `shl_proved` on a `u8` needs its amount within `0..8` whatever the amount's type (decision 9422); `k < 300u64` leaves `k = 9`, a shift past the width, and the `u64` amount's range bounds nothing below 8
//~ ERROR R-OverflowFact @5
//~ UNCHECKED violation fact
pub fn scale(a: u8, k: u64) -> u8 {
    if k < 300u64 { shl_proved(a, k) } else { 0u8 }
}
fn main() -> u8 {
    scale(1u8, 9u64)
}
