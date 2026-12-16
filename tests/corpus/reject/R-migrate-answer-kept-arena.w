// corpus.md §5.P R-migrate-answer-kept-arena ❌ R-Migrate: a `with` whose clause resumes and returns its answer, an arena over a local bump allocator, which the body holds across a call that may move the task to another thread (decision 10903) Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// The moving task holds the arena, which depends on the non-portable `al`: one R-Migrate, at `hop()`. No clause releases the `with`'s value, so its exit enters no backing for it (`Carry::released` is asked only where a clause may release it), and no second report says the exit uses `al` (tests/cli.rs counts the diagnostics).
//~ ERROR R-Migrate @12
use std::alloc::{bump_alloc};
effect K { linear op a() -> Unit; }
handler Pass for K { linear a() cont k { resume k(()) } }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        let x = with h = Pass { h.a(); hop[mv](); a };
        forget x;
        1
    }
} }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
