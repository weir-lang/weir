// corpus.md §5.D R-box-value-region-escape ❌ R-Escape

// `new[p] (1)` boxes an `Int` in the region `Fixed` introduces, as `new[p] Voice { … }` would (R-alloc-handler-region-escape): the box is the `with`'s value, and the region ends with the `with` (R-With), so the box outlives it (region-liveness monitor).
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
use std::alloc::{bump_alloc};
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    let p_buf = array_repeat(0u8, 4096); let v = with p = Fixed(array_view_mut(&mut p_buf), 0usize) { new[p] (1) };
    let x = *v;
    forget v;
    x
}
