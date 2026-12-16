// corpus.md §5.P.2 R-owner-maybe-release-after-migrate ❌ R-Migrate, R-Migrate, R-Migrate, R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// An arena consumed on only some paths is still owned on the others, where it is released after `hop()` through `al` (decision 702): `if coin() { destroy a }` before `hop()` and the block's end, `if false { destroy a }` in a callee `rel(a)` before its `hop()` and its end, `if coin() { forget a }` before `hop()` and an abort that unwinds `a`, and an `on_abort` guard that forgets `a` on one path, migrates, and leaves the rest to the block's end. Ownership joins to *maybe owned*, and a release runs wherever some path may own its owner. Migration monitor.
//~ ERROR R-Migrate @18
//~ ERROR R-Migrate @27
//~ ERROR R-Migrate @38
//~ ERROR R-Migrate @49
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
fn rel[mv: Io](a: Arena) -> Unit { if false { destroy a } else { () }; hop[mv]() }
extern "C" fn frame(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        if coin() { destroy a } else { () };
        hop[mv]();
        n
    }
} }
extern "C" fn param(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        rel[mv](a);
        n
    }
} }
extern "C" fn aborts(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        with c = Catch {
            let a = arena[al]();
            with a { let r = rc[a.alloc](5); destroy r; };
            if coin() { forget a } else { () };
            hop[mv]();
            c.boom()
        }
    }
} }
extern "C" fn guard(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        let v = with c = Catch {
            { if coin() { c.boom() } else { n } } on_abort { if coin() { forget a } else { () }; hop[mv]() };
            forget a;
            n
        };
        v
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { frame(1) +% param(1) +% aborts(1) +% guard(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
