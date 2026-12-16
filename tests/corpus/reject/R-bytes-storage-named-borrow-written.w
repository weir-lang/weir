// corpus.md §5.K.184 R-bytes-storage-named-borrow-written ❌ R-Store: the boundary of A-bytes-storage-named-borrow, a local bound to `&mut self.buf` that the body also writes through after making its bytes storage
// Decision 1841: an operand naming a local is the borrow its `let` binds only where the body names that local nowhere but as `bytes_storage` operands; `*p = array_repeat(0u8, 4096)` writes through it, so the operand names no field and is R-Store, as before. Unchecked: violation borrow-liveness, where the arena places `r` on the replaced bytes.
//~ ERROR R-Store @16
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
        let p = &mut self.buf;
        let m = unsafe { mem_from_ptr(bump_alloc(bytes_storage(p), &mut self.used, &l), l.size) };
        *p = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
