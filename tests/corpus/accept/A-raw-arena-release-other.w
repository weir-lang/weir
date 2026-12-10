// corpus.md §5.K.28 A-raw-arena-release-other ✅
// A heap allocation stays live across an arena's release; the release frees only the arena's storage (interp 4431 with `||` would also free the heap one, and the write after it fires `raw`). Value 5.
//~ OUTCOME value 5
fn main[al: Alloc, f: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    let s = arena[al]();
    let q = with s { alloc_raw<Int>[s.alloc](1usize) };
    unsafe { ptr_write(q, 2); };
    destroy s;
    let r = unsafe { ptr_write(p, 5); ptr_read(p) };
    unsafe { free_raw[f](p, 1usize); };
    r
}
