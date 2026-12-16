// corpus.md §5.O.3 R-region-outlived-allocator ❌ R-Escape, R-DropRow

// The same check (as R-region-sibling-identity) at the end of a user allocator's `with` (`with_exit`): `alloc_ref(t, new[p] V { id: 1 })` inside `with p = Fixed { … }` makes `t: Tracked[Box[p] V]` outlive `p`, and releasing `t` later needs `free⟨p⟩`. Region-liveness monitor.
//~ ERROR R-Escape @13
//~ ERROR R-DropRow @14
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
use std::alloc::{bump_alloc};
struct V: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let p_buf = array_repeat(0u8, 4096); let x = with p = Fixed(array_view_mut(&mut p_buf), 0usize) { let r = alloc_ref(t, new[p] V { id: 1 }); r.id };
    destroy t;
    x
}
