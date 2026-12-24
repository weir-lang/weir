// corpus.md §5.D.1 R-array-repeat-suffix ❌ W-Type (R-IntLit clause 3, R-Array): a length is a `usize`, so a literal whose suffix fixes another type is none
//~ ERROR W-Type @5
fn unsuffixed() -> Array[5] u8 { array_repeat(0u8, 5) }
fn suffixed() -> Array[5] u8 { array_repeat(0u8, 5usize) }
fn other() -> Array[5] u8 { array_repeat(0u8, 5u8) }
fn main() -> Int { 0 }
