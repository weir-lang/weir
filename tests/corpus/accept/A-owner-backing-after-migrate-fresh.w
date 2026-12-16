// corpus.md §5.K.58 A-owner-backing-after-migrate-fresh ✅ R-Migrate: an arena whose backing is installed after `hop()` allocates and is released on the thread the task moved to, while the exclusive `b` that `hop()` left behind is never used again
// A use of an owner checks only its own backings against what migration points left behind (`backing_uids`, decision 698): `c` is not among them. Value 5. (kills `replace Checker<'p>::backing_uids -> Vec<usize> with vec![1]`)
//~ OUTCOME value 5
use std::alloc::{bump_alloc};
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
extern "C" fn f(n: Int) -> Int {
    let buf1 = array_repeat(0u8, 4096);
    let buf2 = array_repeat(0u8, 8192);
    with b = Bump(array_view_mut(&mut buf1), 0usize) {
        hop();
        with c = Bump(array_view_mut(&mut buf2), 0usize) {
            let s = arena[c]();
            let v = with s { let x = rc[s.alloc](n); let y = *x; destroy x; y };
            destroy s;
            v
        }
    }
}
fn main() -> Int { f(5) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
