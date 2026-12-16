// corpus.md §5.K.148 A-bytes-storage-named-borrow ✅ R-Store, R-Loan: A-bytes-storage-own-state with the field's borrow bound to a local first, `let p = &mut self.buf; bytes_storage(p)`
// Decision 1841: the body binds `p` only to `&mut self.buf` and names it only as the operand, so the operand is that borrow; the `let`'s borrow takes the instance's loan of `self.buf` for its life, as the operand `&mut self.buf` would (R-UnsafeScope clause 10). Was R-Store @16 (decision 1280's gap). Value 0.
//~ OUTCOME value 0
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
        let p = &mut self.buf;
        unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(p), &mut self.used, &l), l.size)
        }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
