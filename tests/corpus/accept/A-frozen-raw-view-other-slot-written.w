// corpus.md §5.K.204 A-frozen-raw-view-other-slot-written ✅ value 3: a shared view of slots 0 and 1 of a raw allocation read after slot 3, outside its range, was written; a use of a view whole checks the slots in its range, not the whole allocation
// The view `ptr_slice(q, 2)` is a borrow made after every slot was first written, and slot 3 is written after it: the allocation's `top` is past the view's stamp, so `view_stamp` scans slots 0 and 1, neither written since, and `get` reads 1 + 2 (decision 7100). Kills `src/interp/place.rs:981:18: replace <= with > in M::view_stamp` (decision 7104), under which a `top` past the stamp was the view's own stamp: frozen-referent, on storage no slot of the view had changed.
//~ OUTCOME value 3
use std::slice::{index as slice_get};
fn main[al: Alloc, fr: Free]() -> Int {
    let q = alloc_raw<Int>[al](4usize);
    unsafe { ptr_write(q, 1); ptr_write(ptr_offset(q, 1usize), 2); ptr_write(ptr_offset(q, 2usize), 3); ptr_write(ptr_offset(q, 3usize), 4) };
    let v = unsafe { ptr_slice(q, 2usize) };
    unsafe { ptr_write(ptr_offset(q, 3usize), 9) };
    let x = if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 };
    unsafe { free_raw[fr](q, 4usize) };
    x
}
