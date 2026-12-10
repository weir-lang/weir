// corpus.md §5.K.29 R-raw-copy-overlap ❌ R-UnsafeScope: an overlapping `ptr_copy` inside `unsafe`, plus a `ptr_read` outside it; run unchecked, the overlapping slot ranges fire the `raw` monitor (mutants 5714:33 and 5714:62 `<` -> `>`).
//~ ERROR R-UnsafeScope @11
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let buf = alloc_raw<Int>[al](3usize);
    unsafe {
        ptr_write(buf, 1);
        ptr_write(ptr_offset(buf, 1usize), 2);
        ptr_copy(buf, ptr_offset(buf, 1usize), 2usize); ()
    };
    let z = ptr_read(buf);
    z
}
