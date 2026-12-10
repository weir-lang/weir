// corpus.md §5.W.2 R-realloc-raw-outside-unsafe ❌ R-UnsafeScope: `realloc_raw` outside `unsafe`: it hands back the allocation's new address and kills the old one, which only `unsafe` code may rely on (decision 1420)
//~ ERROR R-UnsafeScope @6
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 5) };
    let q = realloc_raw[al](p, 1usize, 2usize);
    let x = unsafe { ptr_read(q) };
    unsafe { free_raw[al](q, 2usize) };
    x
}
