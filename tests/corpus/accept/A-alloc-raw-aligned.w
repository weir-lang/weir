// corpus.md §5.W.23 A-alloc-raw-aligned ✅ W-Align: `alloc_raw<T>[a](n, A)` allocates its block at `A` when `A` is above `T`'s alignment, and `realloc_raw[a](p, n, m, A)` and `resize_raw[a](p, n, m, A)` keep it: the offset from an `A` boundary is 0 for blocks of the root heap (moved by copy, and past a page by `realloc`), at the page, of an arena (after a 3-byte allocation, and past its 128-byte chunk cap), of a pool, of a user `Alloc` over a buffer, and in a generic function; each first slot reads back 7 after its move (value 35)
// Decision 9560 (W-Align clause 5): the `Layout` handed to `alloc` carries `max(A, align(T))`, so every allocator places the block as `layout_new`'s requests are placed (A-alloc-align-honoured); a `realloc_raw` past a page on the root takes rt.c's `posix_memalign`, copy and `free` path, since glibc's `realloc` keeps only 16. `LINE` is a `usize` `const`, the other operands literals. In `at<T>`, `T`'s alignment is open, so the operand is judged only as a power of two up to the page. Value 35 in both runtimes, at -O0 and -O2: five blocks reading 7, every offset 0.
//~ OUTCOME value 35
use std::alloc::{bump_alloc};
const LINE: usize = 64usize;
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
// `n` `u64`s on a 64-byte boundary, grown to `m`: both blocks' offsets from the boundary, then
// the first slot read back.
fn grow[c: Alloc](n: usize, m: usize) -> usize {
    let p = alloc_raw<u64>[c](n, LINE);
    unsafe { ptr_write(p, 7u64) };
    let o = ptr_align_offset(p, LINE);
    let q = unsafe { realloc_raw[c](p, n, m, LINE) };
    let o2 = ptr_align_offset(q, LINE);
    let v = unsafe { ptr_read(q) };
    unsafe { free_raw[c](q, m) };
    o +% o2 +% wrap<u64, usize>(v)
}
fn at<T>[c: Alloc]() -> usize {
    let p = alloc_raw<T>[c](1usize, 256usize);
    let o = ptr_align_offset(p, 256usize);
    unsafe { free_raw[c](p, 1usize) };
    o
}
fn main[al: Alloc]() -> usize {
    let root = grow[al](8usize, 16usize) +% grow[al](8usize, 1024usize);
    let page = alloc_raw<u8>[al](100usize, 4096usize);
    let po = ptr_align_offset(page, 4096usize);
    unsafe { free_raw[al](page, 100usize) };
    let a = arena[al]();
    let ar = with a {
        let x = alloc_raw<u8>[a.alloc](3usize);
        let g = grow[a.alloc](8usize, 16usize);
        let p = alloc_raw<u64>[a.alloc](8usize, 256usize);
        let grown = unsafe { resize_raw[a.alloc](p, 8usize, 16usize, 256usize) };
        g +% ptr_align_offset(p, 256usize)
    };
    destroy a;
    let pl = pool[al]();
    let pr = with pl { grow[pl.alloc](8usize, 16usize) };
    destroy pl;
    let buf = array_repeat(0u8, 65536);
    let br = with h = Bump(array_view_mut(&mut buf), 0usize) {
        let x = alloc_raw<u8>[h](3usize);
        grow[h](8usize, 16usize)
    };
    root +% po +% ar +% pr +% br +% at<u8>[al]() +% at<Int>[al]()
}
