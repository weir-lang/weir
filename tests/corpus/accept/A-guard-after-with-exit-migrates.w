// corpus.md §5.K.63 A-guard-after-with-exit-migrates ✅ R-Migrate: the abort at `c.throw` leaves `K`'s `with` before it reaches the guard around it, so the state's release enters `al` before the guard's `hop()` may move the task
// Run order (research/run-order.md §4.1): an abort crossing a `with` runs that `with`'s exit (its `finally`, the state's drop) and then the guards outside it. The abort stops at the `with` it crosses and runs the rest of its unwind at that `with`'s end (`Flow::unwinding`, `unwind_past`, decision 727), so the release of `K`'s arena through `al` comes before the guard's migration. Before decision 727 every guard an abort crossed ran at the abort point and the `with`'s exit ran later, on the join of the crossing paths, after the guard had left `al` behind: R-Migrate on a program the migration monitor runs clean. The neighbour R-guard-before-with-exit-migrates puts the guard inside the `with`.
//~ OUTCOME value 1
//~ OUTCOMES value 1 | halt "the executor cancelled the task"
use std::alloc::{bump_alloc};
struct Q: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { let q = alloc_ref(self.o, Q { x: 1 }); () } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
extern "C" fn sb(n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        with c = Catch {
            (with k = K(arena[al]()) { k.e(); c.throw("x") }) on_abort { hop() }
        };
        n
    }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
