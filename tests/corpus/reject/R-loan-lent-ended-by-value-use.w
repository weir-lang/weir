// corpus.md §5.K.148 R-loan-lent-ended-by-value-use ❌ R-Loan: an allocator's clause copies the `&mut` field whose referent its `bytes_storage` lends the region, `let q = self.buf`, then replaces those bytes: the copy, a use of that `&mut` (R-Loan clause 14), ends the loan the instance holds for its life, R-Loan there (clause 16; hole 7291)
// Found by `just mutate-set` (WEIR_MUT_SEED=1, mutant 50870 of R-bytes-storage-referent-replaced; spikes/r7100-loan/mutate-findings/m50870-min.w). From the loans line `eb5109ba0` on, the value use ended the instance's loan in `moved_ends_reborrows` unreported, so the write after it found the loan ended and reported nothing; every loan now ends through `end_loan`, which reports one held for the instance's life whatever ends it. Base `bd8dc47bf` and master `6a3eca4b5` reject it R-Loan at the write. Unchecked: violation borrow-liveness, where the clause's block, on the replaced bytes, is returned.
//~ ERROR R-Loan @17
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
            let q = self.buf;
            mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size)
        };
        *self.buf = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
