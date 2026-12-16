// corpus.md §5.L.4 R-alloc-handler-region-shadow ❌ W-Type

// The inner `with p = Fixed` introduces a region of its own, so its box is not a `Box[p]` of the outer one (region-liveness monitor). The inner `p` introduces a region of its own: its box is not a `Box[p]` of the outer one (decision 27).
//~ ERROR W-Type @12
//~ UNCHECKED violation region-liveness
use std::alloc::{bump_alloc};
struct Voice: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) {
        let v = new[p] Voice { id: 1 };
        let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) { forget v; v = new[p] Voice { id: 2 }; () };
        let x = v.id;
        forget v;
        x
    }
}
//| with p = Fixed { let v = new[p] Voice { id: 1 }; let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) { forget v; v = new[p] Voice { id: 2 }; () }; … }
