// corpus.md §5.V R-ptr-tag-outside-unsafe ❌ R-UnsafeScope: `ptr_tag` outside `unsafe`, then a `ptr_read` of the tagged pointer inside it (decision 2001)
// Setting mark bits makes a pointer no access may use until they are cleared (`ptr_tag(p, 0)`), so `ptr_tag` is unsafe; `ptr_tag_of` only reads them and is safe. Unchecked, the read of the still-tagged pointer fires the `raw` monitor.
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED violation raw
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 7) };
    let q = ptr_tag(p, 1usize);
    let t = ptr_tag_of(q);
    let v = unsafe { ptr_read(q) };
    unsafe { free_raw[fr](p, 1usize) };
    v
}
