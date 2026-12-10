// corpus.md §5.W.2 R-realloc-raw-old-pointer-in-place ❌ R-Linear: `k` is never consumed; unchecked, a read through the pointer `realloc_raw` was handed fires the `raw` monitor even where an arena grew the block in place at the same address
// `p` is the arena's newest block, so it grows in place; natively the read would see 5, but `realloc_raw` promises only the address it returns (decision 1420).
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main[al: Alloc]() -> Int {
    let k = K {};
    let s = arena[al]();
    let x = with s {
        let p = alloc_raw<Int>[s.alloc](1usize);
        unsafe { ptr_write(p, 5) };
        let q = unsafe { realloc_raw[s.alloc](p, 1usize, 2usize) };
        unsafe { ptr_read(p) }
    };
    destroy s;
    x
}
