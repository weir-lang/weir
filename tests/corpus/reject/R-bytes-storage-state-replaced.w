// corpus.md §5.K.148 R-bytes-storage-state-replaced ❌ R-Loan: an allocator over a buffer of its own state assigns the field after making its bytes storage, dropping the bytes the arena's chunk is on
// Decision 1280 (found writing its fix): `bytes_storage(&mut self.buf)` lends `buf` to the handler's own region for the instance's life, so no other write in its clauses or `finally` may replace it. Unchecked: violation borrow-liveness, where the arena places `r`.
//~ ERROR R-Loan @18
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
fn main() -> Int {
    with al = Fixed(array_repeat(0u8, 4096), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
handler Fixed(mut buf: Array[4096] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let m = unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size)
        };
        self.buf = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
