// corpus.md §5.V R-ptr-tag-past-align ❌ R-Linear: `k` is never consumed; unchecked, `ptr_tag(p, 8)` on a pointer to an 8-aligned `Int` fires the `raw` monitor: only the bits below its alignment are free for mark bits (decision 2001)
// Tagging bit 0 (`ptr_tag(p, 1usize)`) is within the alignment and keeps the pointer; 8 is the first bit an `Int` slot's address may have set, so the tag would change the address.
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc, fr: Free]() -> Int {
    let k = K {};
    let p = alloc_raw<Int>[al](1usize);
    let q = unsafe { ptr_tag(p, 1usize) };
    let r = unsafe { ptr_tag(p, 8usize) };
    unsafe { free_raw[fr](p, 1usize) };
    0
}
