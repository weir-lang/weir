// corpus.md §5.W.15 R-shift-usize-width ❌ R-OverflowFact
// `usize` has the 32-bit shift bound of `isize`/`usize` (systems.md §1.1, decision 446): `n < 40` leaves `n = 32` past it, so `shl_proved` is refused even though 64-bit targets would accept the shift.
//~ ERROR R-OverflowFact @5
pub fn scale(a: usize, n: usize) -> usize {
    if 0usize <= n { if n < 40usize { shl_proved(a, n) } else { 0usize } } else { 0usize }
}
fn main() -> usize {
    scale(1usize, 35usize)
}
