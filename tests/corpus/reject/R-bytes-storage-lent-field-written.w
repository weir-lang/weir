// corpus.md §5.K.148 R-bytes-storage-lent-field-written ❌ R-Loan, R-Loan: R-bytes-storage-state-replaced's write through `replace` in `alloc` and through a helper's `&mut` in `free`, each replacing the bytes a chunk is on
// Decision 1280: in every clause and `finally` the instance holds a loan of the place `bytes_storage` lends (decision 1461), which any write of it ends, an `&mut` of it handed to a callee that writes through it included. Unchecked: violation borrow-liveness, where the arena places `r`.
//~ ERROR R-Loan @20
//~ ERROR R-Loan @23
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
fn main() -> Int {
    with al = Fixed(array_repeat(0u8, 4096), 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
fn wipe(b: &mut Array[4096] u8) -> Unit { *b = array_repeat(0u8, 4096) }
handler Fixed(mut buf: Array[4096] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let m = unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size)
        };
        let old = replace(&mut self.buf, array_repeat(0u8, 4096));
        m
    }
    tail free(p: Mem[_]) { wipe(&mut self.buf); discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
