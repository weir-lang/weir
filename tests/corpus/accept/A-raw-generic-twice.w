// corpus.md §5.K.28 A-raw-generic-twice ✅ R-UnsafeOpaque
// The accepted neighbour of R-unsafe-opaque-generic-twice: a raw pointer to a struct holding two instances of one generic struct over plain data, `W<Int>` and `W<Bool>`, exposes nothing opaque.
struct W<T>: destruct { v: T }
struct P<T>: destruct { a: W<Int>, b: W<T> }
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<P<Bool>>[al](1usize);
    unsafe { free_raw[fr](p, 1usize); };
    0
}
