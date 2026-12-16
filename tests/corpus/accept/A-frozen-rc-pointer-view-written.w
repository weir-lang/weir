// corpus.md §5.K.204 A-frozen-rc-pointer-view-written ✅ value 11: A-frozen-view-past-atomic-written with the pointer read out of an `Rc`'s payload instead of loaded from an `Atomic`; a pointer read past a handle leads past one, so its view freezes nothing
// `(*c).p` is read past the `Rc`'s handle, in no handler's state (`Zone::is_past`: `Freeze::Handle`), so the pointer is marked past (`Value::Ptr::past`) and `ptr_slice` of it is a borrow made past a handle (`Zone::past`); `get` reads the 9 written through `q` after the view was made: 9 + 2. Kills `src/interp/place.rs:386:9: replace Zone::is_past -> bool with false` and `src/interp/place.rs:386:30: replace || with && in Zone::is_past` (decision 7259), under which the view froze its slots: frozen-referent.
//~ OUTCOME value 11
use std::slice::{index as slice_get};
struct PH: forget { p: Ptr[heap] Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let q = alloc_raw<Int>[al](2usize);
    unsafe { ptr_write(q, 1); ptr_write(ptr_offset(q, 1usize), 2) };
    let c = rc[al](unsafe { PH { p: q } });
    let r = (*c).p;
    let v = unsafe { ptr_slice(r, 2usize) };
    unsafe { ptr_write(q, 9) };
    let x = if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 };
    destroy c;
    unsafe { free_raw[fr](q, 2usize) };
    x
}
