// corpus.md §5.O.3 R-arena-stores-allocator-box ❌ R-RegionRef

// As R-arena-stores-box with the box from a user allocator's region, `with p = Fixed { alloc_ref(a, new[p] V { id: 1 }) }`, released when its `with` ends. Region-liveness monitor.
//~ ERROR R-RegionRef @11
//~ UNCHECKED violation region-liveness
use std::alloc::{bump_alloc};
struct V: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p_buf = array_repeat(0u8, 4096); let x = with p = Fixed(array_view_mut(&mut p_buf), 0usize) { let r = alloc_ref(a, new[p] V { id: 1 }); r.id };
    x
}
