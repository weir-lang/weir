// corpus.md §5.W.2 A-raw-copy ✅ R-UnsafeScope, R-RawRegion

// Two slots written in one allocation are copied with `ptr_copy` into a second allocation and read back: 4 + 5 = 9.
//~ OUTCOME value 9
fn main[al: Alloc, f: Free]() -> Int {
    let src = alloc_raw<Int>[al](2usize);
    let dst = alloc_raw<Int>[al](2usize);
    unsafe {
        ptr_write(src, 4);
        ptr_write(ptr_offset(src, 1usize), 5);
        ptr_copy(src, dst, 2usize);
        let a = ptr_read(dst);
        let b = ptr_read(ptr_offset(dst, 1usize));
        free_raw[f](src, 2usize);
        free_raw[f](dst, 2usize);
        a +% b
    }
}
