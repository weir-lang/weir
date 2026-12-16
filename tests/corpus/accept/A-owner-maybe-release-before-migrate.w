// corpus.md §5.P.2 A-owner-maybe-release-before-migrate ✅
// As R-owner-maybe-release-after-migrate with each maybe-owned arena released before `hop()`: its block ends first (`frame`), the callee `rel` ends before the caller's `hop()` (`param`), and the abort unwinds it before the `with` returns (`aborts`). Each release uses `al` on the thread that made it (decision 702). Value 9.
//~ OUTCOME value 9
use std::alloc::{bump_alloc};
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
fn rel(a: Arena) -> Unit { if false { destroy a } else { () } }
extern "C" fn frame(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        {
            let a = arena[al]();
            with a { let r = rc[a.alloc](5); destroy r; };
            if coin() { destroy a } else { () };
        };
        hop();
        n
    }
}
extern "C" fn param(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        rel(a);
        hop();
        n
    }
}
extern "C" fn aborts(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let v = with c = Catch {
            let a = arena[al]();
            with a { let r = rc[a.alloc](5); destroy r; };
            if coin() { forget a } else { () };
            c.boom()
        };
        hop();
        v
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main() -> Int { frame(1) +% param(1) +% aborts(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
