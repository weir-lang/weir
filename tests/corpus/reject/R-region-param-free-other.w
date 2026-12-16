// corpus.md §5.D.1 R-region-param-free-other ❌ R-DropRow
// Region parameters `<r: region, q: region>` have distinct binder identities, so `f: Free[q]` does not supply `free⟨r⟩` when destroying `b: Box[r] N` (R-DropRow; ambient monitor).
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
use std::alloc::{bump_alloc};
struct N: forget { x: Int }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn kill<r: region, q: region>(b: Box[r] N) -> Unit { destroy b }
fn main[al: Alloc]() -> Unit {
    let c = arena[al]();
    let p_buf = array_repeat(0u8, 4096); with p = Pool(array_view_mut(&mut p_buf), 0usize) {
        kill(new[p] N { x: 1 })
    }
}
