// corpus.md §5.K.26 R-bytes-type-over-max ❌ W-Type: a `Bytes[n]` type's length is at most 1048576, so `Bytes[1048577]` is refused

//~ ERROR W-Type @4
fn take(b: &Bytes[1048577]) -> Int { 0 }
fn main() -> Int { 0 }
