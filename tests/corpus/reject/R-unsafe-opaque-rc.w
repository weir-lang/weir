// corpus.md §5.K.28 R-unsafe-opaque-rc ❌ R-UnsafeOpaque
// A raw pointer to an `Rc` is rejected: `unsafe` code could copy the count-carrying handle without the checker seeing it.
//~ ERROR R-UnsafeOpaque @5
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Rc[heap] fn(Int) -> Int>[al](1usize);
    unsafe { free_raw[fr](p, 1usize); };
    0
}
