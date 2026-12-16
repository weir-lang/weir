// corpus.md §5.L.4 R-alloc-handler-region-escape ❌ R-Escape

// The `with`'s value is a box in the region `Fixed` introduces (R-With; region-liveness monitor). The `with`'s value is a box in the region `Fixed` introduces, which ends with it (R-With).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
use std::alloc::{bump_alloc};
struct Voice: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    let p_buf = array_repeat(0u8, 4096); let v = with p = Fixed(array_view_mut(&mut p_buf), 0usize) { new[p] Voice { id: 1 } };
    let x = v.id;
    forget v;
    x
}
//| let v = with p = Fixed { new[p] Voice { id: 1 } };
