// corpus.md §5.W.2 A-raw-read-copy-twice ✅ R-UnsafeScope

// `ptr_read` of a `copy` value copies it, so the slot may be read twice: 3 + 3 = 6.
//~ OUTCOME value 6
struct C: forget copy { v: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<C>[al](1usize);
    unsafe {
        ptr_write(p, C { v: 3 });
        let a = ptr_read(p);
        let b = ptr_read(p);
        free_raw[f](p, 1usize);
        a.v +% b.v
    }
}
