// corpus.md §5.K.28 R-unsafe-opaque-generic-twice ❌ R-UnsafeOpaque
// A raw pointer to a struct holding two instances of one generic struct, `W<Int>` and then `W<fn(Int) -> Int>`, is rejected: the opacity check looks at each instance, not each struct name once, so the closure in the second is found.
//~ ERROR R-UnsafeOpaque @7
struct W<T>: destruct { v: T }
struct P<T>: destruct { a: W<Int>, b: W<T> }
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<P<fn(Int) -> Int>>[al](1usize);
    unsafe { free_raw[fr](p, 1usize); };
    0
}
