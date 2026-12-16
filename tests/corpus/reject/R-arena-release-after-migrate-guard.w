// corpus.md §5.P.2 R-arena-release-after-migrate-guard ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// As R-arena-release-after-migrate with the owner's creation guarded, `let a = arena[al]() on_abort {};` (found by mutation: `WEIR_MUT_SEED=1` mutant 337146, `stmt-guard@write > stmt-dup`; decision 698): the owner's backing is the instance its value depends on, which the guard's value carries as a plain `arena[al]()` does, so the release at the block's end still uses `al`, which `hop()` may have left behind. Migration monitor.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]() on_abort {};
        with a {
            let r = rc[a.alloc](5);
            destroy r;
            hop[mv]();
            n
        }
    }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
