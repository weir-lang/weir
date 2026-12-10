// corpus.md §5.W.2 A-raw-arena ✅ R-UnsafeScope, R-UnsafeOpaque

// The same three slots allocated through an arena's `Alloc`, with no `free_raw`: the arena's end frees them. Value 6.
//~ OUTCOME value 6
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    with s {
        let p = alloc_raw<Int>[s.alloc](3usize);
        unsafe {
            ptr_write(p, 1);
            ptr_write(ptr_offset(p, 1usize), 2);
            ptr_write(ptr_offset(p, 2usize), 3);
            let a = ptr_read(p);
            let b = ptr_read(ptr_offset(p, 1usize));
            let c = ptr_read(ptr_offset(p, 2usize));
            (a +% b) +% c
        }
    }
}
