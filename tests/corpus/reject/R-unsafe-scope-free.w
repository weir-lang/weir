// corpus.md §5.W.2 R-unsafe-scope-free ❌ R-UnsafeScope

// `free_raw` twice outside `unsafe`: each call is rejected as R-UnsafeScope; run unchecked, the second free fires the `raw` monitor.
//~ ERROR R-UnsafeScope @10
//~ ERROR R-UnsafeScope @11
//~ UNCHECKED violation raw
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 1) };
    free_raw[f](p, 1usize);
    free_raw[f](p, 1usize);
    0
}
