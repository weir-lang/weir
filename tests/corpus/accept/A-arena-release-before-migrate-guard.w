// corpus.md §5.P.2 A-arena-release-before-migrate-guard ✅
// As R-arena-release-after-migrate-guard with the guarded owner's block ending before `hop()`: its release uses `al` on the thread that made it (decision 698). Value 1.
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
extern "C" fn sb(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        {
            let a = { arena[al]() } on_abort {};
            with a { let r = rc[a.alloc](5); destroy r; };
        };
        hop();
        n
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
