// corpus.md §5.K.148 R-loan-lent-ended-by-store ❌ R-Loan: an allocator's clause stores the `&mut` field whose referent its `bytes_storage` lends the region into a struct after making it storage, then replaces the bytes through the struct: the store ends the loan the instance holds for its life, R-Loan there (clause 16; hole 7291)
// Base `bd8dc47bf` and master `6a3eca4b5` reject it at the write through `h.m`; from the loans line on the store, a use of the `&mut` (R-Loan clause 14), ended the loan unreported and the write found it ended (spikes/r7100-loan/lent/routes.py `reg-ref-f-store-se-wq-*`). A-loan-lent-shared-held is the neighbour: a shared borrow of the place held in the struct. Unchecked: violation borrow-liveness, where the clause's block, on the replaced bytes, is returned.
//~ ERROR R-Loan @20
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
struct Hd: forget { m: &mut Array[4096] u8 }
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
        let h = Hd { m: self.buf };
        *h.m = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
