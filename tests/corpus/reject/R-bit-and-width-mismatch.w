// corpus.md §5.K.33 R-bit-and-width-mismatch ❌ W-Type: `bit_and` of a `u8` and a `u16`; unchecked, the operands of two widths are ill-formed
// (kills `src/interp/arith.rs:10:55: replace match guard ta == tb with true in int_pair`) Two fixed-width operands pair only at one type; the mutant computes at the first one's.
//~ ERROR W-Type @5
//~ UNCHECKED ill-formed
fn main() -> u8 { bit_and(1u8, 2u16) }
