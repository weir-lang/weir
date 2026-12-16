// corpus.md §5.K.47 R-abort-release-after-migrate ❌ R-Migrate: as R-arena-release-after-migrate with the arena released by an abort: `c.boom()` unwinds `a`'s scope after `hop()`, and the release gives `a`'s chunks back through `al`, a non-portable token `hop` may have left behind Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// (kills `src/check/edges.rs:992:52: replace > with ==` and `… with <` in `Checker<'p>::edge_check`) Migration monitor.
//~ ERROR R-Migrate @14
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        with c = Catch {
            let a = arena[al]();
            with a { let r = rc[a.alloc](5); destroy r; };
            hop[mv]();
            c.boom()
        }
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
