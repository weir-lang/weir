// corpus.md §5.W.2 R-realloc-raw-old-pointer ❌ R-Linear: `k` is never consumed; unchecked, a read through the pointer `realloc_raw` was handed fires the `raw` monitor: the allocation is at the address returned, and the old one is no longer storage
// Through the root the block may have moved (`realloc`); the interpreter moves the slots to a new allocation every time, so the old pointer is dead whichever way the block went (decision 1420).
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc]() -> Int {
    let k = K {};
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 5) };
    let q = unsafe { realloc_raw[al](p, 1usize, 2usize) };
    let x = unsafe { ptr_read(p) };
    unsafe { free_raw[al](q, 2usize) };
    x
}
