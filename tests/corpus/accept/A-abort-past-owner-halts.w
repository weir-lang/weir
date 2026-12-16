// corpus.md §5.K.47 A-abort-past-owner-halts ✅ R-Migrate: an abort to a `with` inside `a`'s scope does not release `a`, and the clause halts, so nothing gives `a`'s chunks back through `al` after `hop()` may have left it behind
// (kills `src/check/edges.rs:992:52: replace > with >=` and `src/check/edges.rs:992:56: replace && with ||` in `Checker<'p>::edge_check`) Halt "boom".
//~ OUTCOME halt "boom"
use std::alloc::{bump_alloc};
effect Ex { raise op boom() -> !; }
handler Catch[f: Fatal] for Ex shared { raise boom() { f.fatal("boom") } }
fn main[f: Fatal]() -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        with c = Catch[f] { hop(); c.boom() }
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
