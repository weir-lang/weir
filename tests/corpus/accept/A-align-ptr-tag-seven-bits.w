// corpus.md §5.W.23 A-align-ptr-tag-seven-bits ✅ R-UnsafeScope: a pointer to an `align(128)` type leaves its 7 low bits free: `ptr_tag(p, 127)` keeps it, `ptr_tag_of` reads 127 back, and the untagged pointer reaches the value (R-Provenance clause 3; decision 3877)
// Value: the mark bits read back (127) plus the value read through the untagged pointer (5).
//~ OUTCOME value 132
struct C: forget copy align(128) { a: u64 }
fn main[al: Alloc]() -> usize {
    let p = alloc_raw<C>[al](1usize);
    unsafe { ptr_write(p, C { a: 5u64 }) };
    let t = unsafe { ptr_tag(p, 127usize) };
    let bits = ptr_tag_of(t);
    let q = unsafe { ptr_tag(t, 0usize) };
    let v = unsafe { ptr_read(q) };
    unsafe { free_raw[al](q, 1usize) };
    bits +% wrap<u64, usize>(v.a)
}
