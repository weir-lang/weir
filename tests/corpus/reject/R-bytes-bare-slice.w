// corpus.md §5.Z.2 R-bytes-bare-slice ❌ W-Type

// An unsized `Bytes` is written only behind `&` or `&mut`, so a bare `Bytes` parameter is refused.
//~ ERROR W-Type @5
fn take(b: Bytes) -> Int { 0 }
fn main() -> Int { 0 }
