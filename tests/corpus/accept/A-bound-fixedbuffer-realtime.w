// corpus.md §5.L.13 A-bound-fixedbuffer-realtime ✅ a function within `realtime` allocates through an `Alloc` capability whose handler serves a fixed buffer and refuses past it
// `realtime` is `ground {halt} edges {A}` with its names open (effect-bounds.md §4.5): the `Alloc` capability is admitted by its names, and the `Fixed` instance supplied for it has clause row `{}` (its `fallible` refusal is an A edge, which `realtime` admits), within the limit (R-Residual, R-BoundSupply). Before, as R-loc-residual-declared-cap, the alias `{ Signal, Panic, Fatal, Process }` excluded `Alloc` by name: design.md §7's request for "an RT-safe handler" (decision 5507).
//~ OUTCOME value ()
use std::alloc::{bump_alloc};
struct Voice: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { if l.size > 16usize { abort(()) } else { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn cb[
    a: Alloc
]() -> Unit within realtime {
    let v = new[a] Voice { id: 1 };
    forget v
}
fn main() -> Unit { let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) { cb[p]() } }
