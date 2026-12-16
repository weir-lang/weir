// corpus.md §5.P.2 R-arena-release-after-migrate-wrappers ❌ R-Migrate, R-Migrate, R-Migrate, R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-arena-release-after-migrate's owner made by a block (`{ arena[al]() }`), a branch, a call returning it (`mk[al]()`), and held by a `Mutex` released at its scope's end (decision 698): each owner depends on `al`'s instance whatever produced it, and its release after `hop()` uses `al` there. Migration monitor.
//~ ERROR R-Migrate @15
//~ ERROR R-Migrate @24
//~ ERROR R-Migrate @33
//~ ERROR R-Migrate @43
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
fn mk[c: Alloc]() -> Arena { arena[c]() }
extern "C" fn blk(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = { arena[al]() };
        with a { let r = rc[a.alloc](5); destroy r; };
        hop[mv]();
        n
    }
} }
extern "C" fn br(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = if n > 0 { arena[al]() } else { arena[al]() };
        with a { let r = rc[a.alloc](5); destroy r; };
        hop[mv]();
        n
    }
} }
extern "C" fn call(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = mk[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        hop[mv]();
        n
    }
} }
extern "C" fn held(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        let m = mutex(a);
        hop[mv]();
        n
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { blk(1) +% br(1) +% call(1) +% held(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
