// corpus.md §5.W.23 A-alloc-raw-zero-block ✅ W-Align: an `alloc_raw` of no slots on the root is a block of no bytes at an address aligned to `max(A, 16)` and to no larger power of two, in both runtimes; growing it past a page or by copy gives a block that holds what is written, and freeing it is allowed (value 4209)
// Decision 14224: natively the root's `alloc` of no bytes takes no heap block and answers the address `max(align, 16)` (rt.c `ZERO_BLOCK`), where the interpreter puts every root block's base (decision 3871), so `ptr_align_offset` to twice the alignment answers the alignment in both: 16 for `u8` (to 32), 64 (to 128) and 4096 (to 8192), 4176. `realloc_raw` from no slots past a page takes a fresh block (rt.c `weir_rt_heap_realloc`'s `old == 0`), at a 64-byte boundary (offset 0), its first slot reading back 7; below a page the program moves it, its first slot 26; and `free_raw` of the block of no bytes frees nothing. 4176 + 7 + 26 = 4209 in both runtimes, at -O0 and -O2.
//~ OUTCOME value 4209
const LINE: usize = 64usize;
const PAGE: usize = 4096usize;
fn main[al: Alloc]() -> usize {
    let a = alloc_raw<u8>[al](0usize);
    let b = alloc_raw<u8>[al](0usize, LINE);
    let c = alloc_raw<u8>[al](0usize, PAGE);
    let offs = ptr_align_offset(a, 32usize) +% ptr_align_offset(b, 128usize) +% ptr_align_offset(c, 8192usize);
    unsafe { free_raw[al](a, 0usize) };
    unsafe { free_raw[al](b, 0usize) };
    unsafe { free_raw[al](c, 0usize) };
    let z = alloc_raw<u64>[al](0usize, LINE);
    let big = unsafe { realloc_raw[al](z, 0usize, 1024usize, LINE) };
    unsafe { ptr_write(big, 7u64) };
    let bo = ptr_align_offset(big, LINE);
    let bv = unsafe { ptr_read(big) };
    unsafe { free_raw[al](big, 1024usize) };
    let s = alloc_raw<u64>[al](0usize);
    let small = unsafe { realloc_raw[al](s, 0usize, 2usize) };
    unsafe { ptr_write(small, 26u64) };
    let sv = unsafe { ptr_read(small) };
    unsafe { free_raw[al](small, 2usize) };
    offs +% bo +% wrap<u64, usize>(bv) +% wrap<u64, usize>(sv)
}
