// corpus.md §5.K.63 R-guard-before-with-exit-migrates ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// A-guard-after-with-exit-migrates with the guard inside `K`'s `with`: the abort runs the guard's `hop()` first, which may move the task, and the state's release then enters `al`, a non-portable token left behind (decision 727). Migration monitor.
//~ ERROR R-Migrate @14
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
struct Q: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { let q = alloc_ref(self.o, Q { x: 1 }); () } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        with c = Catch {
            with k = K(arena[al]()) { k.e(); c.throw("x") on_abort { hop[mv]() } }
        };
        n
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
