// corpus.md §5.W.23 R-align-ptr-tag-past-128 ❌ R-Linear: `k` is never consumed; unchecked, `ptr_tag(p, 128)` on a pointer to an `align(128)` struct fires the `raw` monitor: its 7 low bits are free and bit 7 is not (decision 3877)
// `ptr_tag(p, 127usize)` keeps the pointer (the struct's own field, a `u64`, would leave only 3 bits); 128 is the first bit a `C` slot's address may have set.
//~ ERROR R-Linear @8
//~ UNCHECKED violation raw
struct K: linear {}
struct C: forget copy align(128) { a: u64 }
fn main[al: Alloc, fr: Free]() -> Int {
    let k = K {};
    let p = alloc_raw<C>[al](1usize);
    let q = unsafe { ptr_tag(p, 127usize) };
    let r = unsafe { ptr_tag(p, 128usize) };
    unsafe { free_raw[fr](p, 1usize) };
    0
}
