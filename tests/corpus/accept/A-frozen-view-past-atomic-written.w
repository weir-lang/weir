// corpus.md §5.K.204 A-frozen-view-past-atomic-written ✅ value 11: a shared view cut from a pointer loaded from an `Atomic` cell read after a slot in its range was written; a pointer published through an `Atomic` leads past a handle, so its view freezes nothing
// An `Atomic` cell is storage every holder may write through, so `atomic_load` gives a pointer past a handle (`Value::Ptr::past`, `from_atomic_val`), `ptr_slice` of it is a borrow made past a handle (`Past::Handle`, `Zone::past`), and `get` reads the 9 written through `q` after the view was made: 9 + 2 (core.md §8.23 *[GAP]s*, decision 7100). Kills `src/interp/raw.rs:57:5: replace ptr_past -> bool with false` (decision 7104), under which the view was a borrow made outside a handle and the read frozen-referent.
//~ OUTCOME value 11
use std::slice::{index as slice_get};
fn main[al: Alloc, fr: Free]() -> Int {
    let q = alloc_raw<Int>[al](2usize);
    unsafe { ptr_write(q, 1); ptr_write(ptr_offset(q, 1usize), 2) };
    let c = atomic(q);
    let r = atomic_load(&c, Relaxed);
    let v = unsafe { ptr_slice(r, 2usize) };
    unsafe { ptr_write(q, 9) };
    let x = if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 };
    unsafe { free_raw[fr](q, 2usize) };
    x
}
