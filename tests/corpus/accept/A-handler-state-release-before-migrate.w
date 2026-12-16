// corpus.md §5.P.2 A-handler-state-release-before-migrate ✅
// As R-handler-state-release-after-migrate with the `with` ended before `hop()`: the state's release uses `al` on the thread that made it (decision 704). Value 1.
//~ OUTCOME value 1
use std::alloc::{bump_alloc};
struct Q: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { let q = alloc_ref(self.o, Q { x: 1 }); () } }
extern "C" fn sb(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let v = with k = K(arena[al]()) { k.e(); n };
        hop();
        v
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
