// corpus.md §5.K.29 A-raw-copy-adjacent ✅ R-UnsafeScope, R-RawRegion

// Two copies inside one allocation whose slot ranges touch but do not overlap: slots 0..2 to 2..4, then 2..4 to 0..2. Slot 0 = 1 and slot 3 = 2 at the end: 1 + 2 = 3. interp.rs raw overlap check must not flag touching ranges (mutants 5714:33 and 5714:62 `<` -> `<=`).
//~ OUTCOME value 3
fn main[al: Alloc, f: Free]() -> Int {
    let buf = alloc_raw<Int>[al](4usize);
    unsafe {
        ptr_write(buf, 1);
        ptr_write(ptr_offset(buf, 1usize), 2);
        ptr_write(ptr_offset(buf, 2usize), 3);
        ptr_write(ptr_offset(buf, 3usize), 4);
        ptr_copy(buf, ptr_offset(buf, 2usize), 2usize);
        ptr_copy(ptr_offset(buf, 2usize), buf, 2usize);
        let a = ptr_read(buf);
        let b = ptr_read(ptr_offset(buf, 3usize));
        free_raw[f](buf, 4usize);
        a +% b
    }
}
