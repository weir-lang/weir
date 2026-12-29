// corpus.md §5.K.207 R-entryfact-const-that-wraps-at-its-width ❌ R-EntryFact: a `u8` `const` of `250 +% 10` is 4, and a call that asks for more than 200 is refused it
// It was taken for 260, the sum at 64 bits.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
const A: u8 = 250 +% 10;
fn above(x: u8) -> Int requires x > 200 { 1 }
fn main() -> Int { above(A) }
