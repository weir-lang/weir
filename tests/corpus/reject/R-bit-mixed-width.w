// corpus.md §5.W.15 R-bit-mixed-width ❌ W-Type
// The bitwise operators take two operands of one type, as fixed-width arithmetic does (decision 446): `bit_and(a, b)` with `a: u8` and `b: u32` is refused, with no implicit widening.
//~ ERROR W-Type @5
pub fn mask(a: u8, b: u32) -> u8 {
    bit_and(a, b)
}
fn main() -> u8 {
    mask(1, 2)
}
