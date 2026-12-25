// corpus.md §5.V R-unsafe-fn-call ❌ R-UnsafeScope: an `unsafe fn` called outside `unsafe` asks its promise of nobody, in a closure inside the block too, whose body runs where it is called; its own body admits no raw operation (clause 12)
// Unchecked, `nth(p, 2)` reads past the two slots `p` has.
//~ ERROR R-UnsafeScope @7
//~ ERROR R-UnsafeScope @11
//~ ERROR R-UnsafeScope @13
//~ UNCHECKED violation raw
unsafe fn nth(p: Ptr[heap] Int, i: usize) -> Int { ptr_read(ptr_offset(p, i)) }
fn main[a: Alloc[heap]]() -> Int {
    let p = alloc_raw<Int>[a](2usize);
    unsafe { ptr_write(p, 1); ptr_write(ptr_offset(p, 1usize), 2) };
    let n = nth(p, 2usize);
    let m = unsafe {
        let f = || -> Int { nth(p, 1usize) };
        f()
    };
    unsafe { free_raw[a](p, 2usize) };
    n +% m
}
