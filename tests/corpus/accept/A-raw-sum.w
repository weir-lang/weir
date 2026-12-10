// corpus.md §5.W.2 A-raw-sum ✅ R-UnsafeScope, R-UnsafeOpaque

// Three `Int` slots from the heap through `alloc_raw`, written and read inside `unsafe`, then returned with `free_raw`: 1 + 2 + 3 = 6.
//~ OUTCOME value 6
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[al](3usize);
    unsafe {
        ptr_write(p, 1);
        ptr_write(ptr_offset(p, 1usize), 2);
        ptr_write(ptr_offset(p, 2usize), 3);
        let a = ptr_read(p);
        let b = ptr_read(ptr_offset(p, 1usize));
        let c = ptr_read(ptr_offset(p, 2usize));
        free_raw[f](p, 3usize);
        (a +% b) +% c
    }
}
