// corpus.md §5.E A-rt-pool ✅ R-Residual (clause and ctor rows of `fixed` are `{}`)

// --- shared setup ---
use std::alloc::{bump_alloc};
struct Voice: forget { id: Int }
// --- case ---

//~ OUTCOME value ()
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { if l.size > 16usize { abort(()) } else { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb() -> Unit within realtime { let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) { let v = new[p] Voice { id: 1 }; forget v } }
fn main() -> Unit { cb() }
//| fn cb(out: &mut [f32]) within realtime {
//|     let mut buf = [0u8; 4096];
//|     with fixed(&mut buf) { let v = Vec::with_capacity(16); render_with(&v, out); }
//| }
