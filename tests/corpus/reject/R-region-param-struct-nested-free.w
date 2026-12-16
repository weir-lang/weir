// corpus.md §5.D.1 R-region-param-struct-nested-free ❌ R-DropRow
// Destroying a homed struct `W[r]` that owns `Box[home] N` in `fn drop_w<r: region, q: region>[f: Free[q]](w: W[r])` requires `free⟨r⟩`, which `Free[q]` does not supply (R-DropRow; ambient monitor).
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
use std::alloc::{bump_alloc};
struct N: forget { x: Int }
struct W: forget { b: Box[home] N }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn drop_w<r: region, q: region>(w: W[r]) -> Unit { destroy w }
fn main[al: Alloc]() -> Unit {
    let c = arena[al]();
    let p_buf = array_repeat(0u8, 4096); with p = Pool(array_view_mut(&mut p_buf), 0usize) {
        let w = W { b: new[p] N { x: 1 } };
        drop_w(w)
    }
}
