// corpus.md §5.P.2 A-owner-param-release-before-migrate ✅
// As R-owner-param-release-after-migrate with `rel` destroying `a` before `hop()`: the release uses `al` on the thread that made it, so `rel` holds nothing of the caller's across its migration (decision 699). Value 1.
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
fn rel(a: Arena) -> Unit { destroy a; hop() }
extern "C" fn sb(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        rel(a);
        n
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
