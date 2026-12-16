// corpus.md §5.K.26 R-bytes-type-over-max ❌ W-Type: a `Array[n] u8` type's length is at most 1048576, so `Array[1048577] u8` is refused

//~ ERROR W-Type @4
fn take(b: &Array[1048577] u8) -> Int { 0 }
fn main() -> Int { 0 }
