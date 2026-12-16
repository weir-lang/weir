// corpus.md §5.K.192 A-bytes-storage-named-borrow-after-let ✅ R-Store, R-Loan: A-bytes-storage-named-borrow with another local bound before `p`
// Decision 1920's survivors `y != x` → `==` and `||` → `&&` in `storage_operands`' `bound_here`: a binder of another name says nothing of whether `p` names only the borrows its `let`s bind. Under each mutant `let n = l.size` was taken for a binding of `p`, so the operand named no field and was R-Store @18. Value 0.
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
        let n = l.size;
        let p = &mut self.buf;
        unsafe {
            mem_from_ptr(bump_alloc(bytes_storage(p), &mut self.used, &l), n)
        }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
