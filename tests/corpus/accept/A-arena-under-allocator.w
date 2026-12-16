// corpus.md §5.K.14 A-arena-under-allocator ✅ A user allocator in scope binds only its own region; an outer arena stays a region in scope under it
// The receiver is exclusive: a `shared` one reaches `*self.buf` through its state, where `&mut *self.buf` writes through an `&mut` that is a shared borrow there (W-Type, decision 7711).
// (kills `src/check/places.rs:239:50: replace && with || in Checker<'p>::region_binder`)
//~ OUTCOME value 3
use std::alloc::{bump_alloc};
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p_buf = array_repeat(0u8, 4096); with p = Pool(array_view_mut(&mut p_buf), 0usize) {
        let r = alloc_ref(a, 3);
        *r
    }
}
//| handler Pool: shared for Alloc { fallible alloc(l: Layout) { () } }
//| fn main() -> Int {
//|     let a = arena();
//|     with p = Pool {
//|         let r = alloc_ref(a, 3);
//|         *r
//|     }
//| }
