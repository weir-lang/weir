// corpus.md §5.K.4 A-rt-local-arena ✅ R-Residual A local arena's `alloc` has an empty clause row, so it is no residual atom (R-Residual)

// --- shared setup ---
use std::alloc::{bump_alloc};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
// --- case ---

//~ OUTCOME value 5
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb() -> Int within realtime { let al_buf = array_repeat(0u8, 4096); with al = Fixed(array_view_mut(&mut al_buf), 0usize) { let s = arena[al](); with s { work[s.alloc](5) } } }
fn main() -> Int { cb() }
//| fn cb() -> Int within realtime { with al = Fixed { let s = arena[al](); with s { work[s.alloc](5) } } }
//| fn main() -> Int { cb() }
