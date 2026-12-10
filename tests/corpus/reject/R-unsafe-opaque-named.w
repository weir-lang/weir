// corpus.md §5.K.28 R-unsafe-opaque-named ❌ R-UnsafeOpaque
// A raw pointer to a struct holding a closure is rejected: the opacity check looks through the struct's fields to the closure.
//~ ERROR R-UnsafeOpaque @6
struct S: forget { f: fn(Int) -> Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<S>[al](1usize);
    unsafe { free_raw[fr](p, 1usize); };
    0
}
