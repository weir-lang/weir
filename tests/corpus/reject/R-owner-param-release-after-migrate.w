// corpus.md §5.P.2 R-owner-param-release-after-migrate ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `rel` receives the arena `a` and releases it at its end, after `hop()` (decision 699): the release gives `a`'s chunks back through the caller's `al`, which `rel` does not see, so `rel` holds `a` across its migration (`holds_params`) and the caller's argument, over a non-portable backing, may not move. Migration monitor.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
fn rel[mv: Io](a: Arena) -> Unit { hop[mv]() }
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        rel[mv](a);
        n
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
