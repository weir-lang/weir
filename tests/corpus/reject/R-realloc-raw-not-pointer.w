// corpus.md §5.K.153 R-realloc-raw-not-pointer ❌ W-Type: `realloc_raw` of a value that is no raw pointer is W-Type there alone: what it returns has no type to be wrong, so the read through it reports nothing more
// (kills `src/check/raw.rs:181:36: replace == with != in Checker<'p>::check_raw`) Decision 1420: without a pointer `realloc_raw` has no region or pointee to return a `Ptr[r] T` of, so its type is the error type, which `ptr_read` takes; under the mutant it is `resize_raw`'s `Bool`, and `ptr_read(q)` is W-Type @7 too.
//~ ERROR W-Type @6
fn main[al: Alloc]() -> Int {
    let p = 5;
    let q = unsafe { realloc_raw[al](p, 1usize, 2usize) };
    unsafe { ptr_read(q) }
}
