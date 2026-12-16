// corpus.md §5.K.148 R-bytes-storage-span-home-moved ❌ R-Escape, R-Par: `w` is taken apart while a span of its bytes lives, so the address `bytes_storage` gives the span depends on whether the other branch's `slice` of the binder `b` ran first
// Unchecked, the span cut from the struct field (address 1) and the slice of the binder holding the same bytes (address 16) record two homes for one object: run first, the slice's makes the allocation 16-aligned (value 16), else it is 1 off (value 1). Sleep sets must reach both; the home's change is a write of the object (decision 3921). A byte array moves only inside what holds it: by value it is copied to a fresh object (decision 4865).
//~ ERROR R-Par @25
//~ ERROR R-Escape @32
//~ ERROR R-Par @32
//~ ERROR R-Escape @33
//~ ERROR R-Par @33
//~ ERROR R-Escape @34
use std::alloc::{bump_alloc};
struct W: forget { b: Array[64] u8 }
handler Off(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let base = unsafe { bytes_storage(&mut *self.buf) };
        unsafe { mem_from_ptr(bump_alloc(base, &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[p: Panic, th: Threads]() -> Int {
    let w = W { b: array_repeat(0u8, 64) };
    let s = slice_mut[p](array_view_mut(&mut w.b), 0, 64);
    let r = atomic(0usize);
    let q = atomic(0usize);
    match w { W(b) => {
        par[th] i in 0..2 {
            atomic_load(&q, Relaxed);
            if i == 0 {
                let t = slice[p](array_view(&b), 0, 1);
                atomic_load(&q, Relaxed);
                ()
            } else {
                with o = Off(s, 0usize) {
                    let x = alloc_raw<u8>[o](1usize);
                    let k = unsafe { ptr_align_offset(x, 16usize) };
                    atomic_load(&q, Relaxed);
                    atomic_store(&r, k, SeqCst)
                }
            }
        };
        if atomic_load(&r, SeqCst) == 0usize { 16 } else { 1 }
    } }
}
