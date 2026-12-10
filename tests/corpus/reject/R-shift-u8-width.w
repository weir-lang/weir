// corpus.md §5.W.15 R-shift-u8-width ❌ R-OverflowFact
// The shift bound of `u8` is its own width, 8 (decision 446): `n < 16` leaves `n = 9` a shift past the width, so `shl_proved` is refused even though it is below 64.
//~ ERROR R-OverflowFact @5
pub fn scale(a: u8, n: u8) -> u8 {
    if 0u8 <= n { if n < 16u8 { shl_proved(a, n) } else { 0u8 } } else { 0u8 }
}
fn main() -> u8 {
    scale(1u8, 9u8)
}
