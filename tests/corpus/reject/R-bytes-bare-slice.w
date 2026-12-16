// corpus.md §5.Z.2 R-bytes-bare-slice ❌ W-Type

// An unsized `Slice u8` is written only behind `&` or `&mut`, so a bare `Slice u8` parameter is refused.
//~ ERROR W-Type @5
fn take(b: Slice u8) -> Int { 0 }
fn main() -> Int { 0 }
