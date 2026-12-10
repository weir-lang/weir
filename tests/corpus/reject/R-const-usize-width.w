// corpus.md §5.W.16 R-const-usize-width ❌ R-Comptime

// `1usize << 40` is computed, but the value is outside the 32-bit range in which compile-time `usize` values must lie, so that a value is the same on every target (R-Comptime clause 4). Static only.
//~ ERROR R-Comptime @5
const N: usize = shl[Panic](1usize, 40usize);
fn main() -> usize { N }
//| const N: usize = 1usize << 40;
