// corpus.md §5.K.148 R-bytes-storage-referent-replaced ❌ R-Loan: the corpus's `Bump` assigns `*self.buf` after making its bytes storage, dropping the caller's buffer the arena's chunk is on
// Decision 1280 (found writing its fix): `bytes_storage(&mut *self.buf)` lends what the field borrows to the handler's own region as `&mut self.buf` lends the field. Unchecked: violation borrow-liveness, where the arena places `r`.
//~ ERROR R-Loan @19
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
fn main() -> Int {
    let b: Array[4096] u8 = array_repeat(0u8, 4096);
    with al = Bump(&mut b, 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
handler Bump(mut buf: &mut Array[4096] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let m = unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size)
        };
        *self.buf = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
