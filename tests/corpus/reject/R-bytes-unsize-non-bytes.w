// corpus.md §5.K.26 R-bytes-unsize-non-bytes ❌ W-Type: a `&Bytes` parameter takes only a borrow of a byte buffer, so a `&Int` argument is refused

//~ ERROR W-Type @5
fn take(b: &Bytes) -> Int { 0 }
fn main() -> Int { let x = 1; take(&x) }
