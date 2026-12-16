// corpus.md §5.K.204 A-frozen-state-pointer-view-written ✅ value 11: A-frozen-rc-pointer-view-written with the pointer read in a clause through the `&mut PH` the handler's state holds
// The walk to `(*self.s).p` left `h`'s state through an `&mut` made outside it, so it is past no handle (`Freeze::Open`) but past the instance's state (`Zone::state`), and `Zone::is_past` marks the pointer past: the view freezes nothing, and `get` reads 9 + 2. Kills `src/interp/place.rs:386:30: replace || with && in Zone::is_past` and `src/interp/place.rs:386:9: replace Zone::is_past -> bool with false` (decision 7259), under which the view froze its slots: frozen-referent.
//~ OUTCOME value 11
use std::slice::{index as slice_get};
struct PH: forget { p: Ptr[heap] Int }
effect Gp { tail op ptr() -> Ptr[heap] Int; }
handler H(mut s: &mut PH) for Gp { tail ptr() { (*self.s).p } }
fn main[al: Alloc, fr: Free]() -> Int {
    let q = alloc_raw<Int>[al](2usize);
    unsafe { ptr_write(q, 1); ptr_write(ptr_offset(q, 1usize), 2) };
    let ph = unsafe { PH { p: q } };
    let x = with h = H(&mut ph) {
        let r = h.ptr();
        let v = unsafe { ptr_slice(r, 2usize) };
        unsafe { ptr_write(q, 9) };
        if 1usize < v.len { slice_get<Int>(v, 0usize) +% slice_get<Int>(v, 1usize) } else { 0 }
    };
    unsafe { free_raw[fr](q, 2usize) };
    x
}
