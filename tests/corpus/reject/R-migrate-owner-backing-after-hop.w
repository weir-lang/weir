// corpus.md §5.K.50 R-migrate-owner-backing-after-hop ❌ R-Migrate, R-Bound: `alloc_ref`, `gen_free` and `destroy` of an owner run its backing's clauses, so each uses a non-portable backing a migration point left behind Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// (kills `src/check/builtins.rs:488:9: replace Checker<'p>::through_backing -> Eff with Default::default()`, `src/check/builtins.rs:509:9: replace Checker<'p>::enter_backing -> Eff with Default::default()`, `src/check/builtins.rs:2118:23: replace == with != in Checker<'p>::check_gen_op`) R-arena-release-after-migrate's neighbour: after `hop()` nothing names `al`, but an allocation (`alloc_ref`), a node's return (`gen_free`, not `gen_live`) and a release go through it; `fin` and `finp` destroy owners whose backing they do not see. Migration monitor.
//~ ERROR R-Migrate @15
//~ ERROR R-Migrate @36
//~ ERROR R-Bound @42
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
struct B: forget { x: Int }
fn fin(t: Tracked) -> Unit { destroy t }
fn finp(p: Pool) -> Unit { destroy p }
extern "C" fn put(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let t = tracked_arena[al]();
        hop[mv]();
        let r = alloc_ref(t, B { x: 1 });
        fin(t);
        n
    }
} }
fn give[pa: Panic, mv: Io](n: Int) -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let p = pool[al]();
        let g = gen_new(p, B { x: 1 });
        hop[mv]();
        gen_free[pa](p, g);
        finp(p);
        n
    }
}
extern "C" fn rel(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let t = tracked_arena[al]();
        hop[mv]();
        destroy t;
        n
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main[pa: Panic]() -> Int { with mv = WorkStealing { put(1) +% give[pa, mv](1) +% rel(1) } }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
