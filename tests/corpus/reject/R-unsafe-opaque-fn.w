// corpus.md §5.K.28 R-unsafe-opaque-fn ❌ R-UnsafeOpaque
// A raw pointer to a closure is rejected: `unsafe` code could forge or copy a closure value, which the checker tracks by its captures.
//~ ERROR R-UnsafeOpaque @5
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<fn(Int) -> Int>[al](1usize);
    unsafe { free_raw[fr](p, 1usize); };
    0
}
