// `alloc_raw<T>[a](n, A)` and `realloc_raw[a](p, n, m, A)` (W-Align clause 5, decision 9560):
// natively each block's address is a multiple of `A`, read by `ptr_align_offset` at `A` from 32 to
// the page, on the root heap (`malloc` at 16 or below, `posix_memalign` past it, a `realloc_raw`
// past a page through rt.c's aligned move) and in an arena (padded, past 128 a dedicated chunk);
// every offset is 0 and the slots read back, as in the interpreter.
// Replaces tests/native.rs `alloc_raw_aligned_differential`.
fn grow[c: Alloc](n: usize, m: usize) -> usize {
    let p = alloc_raw<u64>[c](n, 128usize);
    unsafe { ptr_write(p, 5u64) };
    let o = ptr_align_offset(p, 128usize);
    let q = unsafe { realloc_raw[c](p, n, m, 128usize) };
    let v = unsafe { ptr_read(q) };
    let o2 = ptr_align_offset(q, 128usize);
    unsafe { free_raw[c](q, m) };
    o *% 1000usize +% o2 *% 100usize +% wrap<u64, usize>(v)
}
fn offs[c: Alloc]() -> usize {
    let a = alloc_raw<u8>[c](3usize, 32usize);
    let b = alloc_raw<u32>[c](5usize, 512usize);
    let d = alloc_raw<u16>[c](7usize, 4096usize);
    let o = ptr_align_offset(a, 32usize) +% ptr_align_offset(b, 512usize) +% ptr_align_offset(d, 4096usize);
    unsafe { free_raw[c](a, 3usize); free_raw[c](b, 5usize); free_raw[c](d, 7usize) };
    o
}
fn main[al: Alloc]() -> usize {
    let root = offs[al]() +% grow[al](4usize, 8usize) +% grow[al](4usize, 2048usize);
    let ar = arena[al]();
    let r = with ar {
        let x = alloc_raw<u8>[ar.alloc](1usize);
        offs[ar.alloc]() +% grow[ar.alloc](4usize, 8usize) +% grow[ar.alloc](4usize, 2048usize)
    };
    destroy ar;
    root +% r
}

//> outcome: value 20
//> trace:
