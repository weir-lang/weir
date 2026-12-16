// corpus.md §5.K.58 R-owner-maybe-release-exit-after-migrate ❌ R-Migrate: a `return` releases an arena consumed on only some paths, after `hop()` left its backing behind Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// As R-owner-maybe-release-after-migrate's `frame` with the block left by `return n`: the exit's own copy of the flow (`Flow::fork`) keeps the arena *maybe owned*, so the release the exit runs on the paths that still own it uses `al`, which `hop()` may have left on another thread (decision 702). Migration monitor. (kills `delete field maybe from struct Flow expression in Flow::fork`)
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
extern "C" fn frame(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        if coin() { destroy a } else { () };
        hop[mv]();
        return n;
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { frame(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
