// corpus.md §5.P.2 R-handler-state-release-after-migrate ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `K`'s state holds the arena its constructor was given; `K` has no `finally`, so the `with` drops the state at its end, after `hop()`, and that release gives the arena's chunks back through `al`, a non-portable token `hop` may have left behind (decision 704). Migration monitor.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
struct Q: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { let q = alloc_ref(self.o, Q { x: 1 }); () } }
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        with k = K(arena[al]()) { k.e(); hop[mv](); n }
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
