// corpus.md §5.K.148 R-bytes-storage-clause-local ❌ R-Store: an allocator's `alloc` makes storage of a byte array local to the clause, which ends with it while the arena keeps a chunk of it
// The repro of decision 1280 (found by mutation: `WEIR_MUT_SEED=20261141` mutant 833664 of A-abort-past-owner-halts, `stmt-copy > expr-replace`). `bytes_storage` makes the bytes storage of the handler's own region, which lives as long as the instance, so they must be bytes under a field of `self`; the arena places `r` on the chunk after the clause has dropped them. Unchecked: violation borrow-liveness.
//~ ERROR R-Store @17
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
fn main() -> Int {
    let al_buf = array_repeat(0u8, 4096);
    with al = Bump(array_view_mut(&mut al_buf), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let mine = array_repeat(0u8, 4096);
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut mine), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
