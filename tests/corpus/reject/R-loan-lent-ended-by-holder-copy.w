// corpus.md §5.K.148 R-loan-lent-ended-by-holder-copy ❌ R-Loan: R-loan-lent-ended-by-value-use with the `&mut` in a field of a by-value struct field, `let q = self.r` copying the holder, then `*self.r.m` replaced: the copy ends the loan the instance holds for its life, R-Loan there (clause 16; hole 7291)
// Base `bd8dc47bf` and master `6a3eca4b5` accept it, and without the copy too (where the loans line rejects it at the write); the loans line's T3 (R-Loan clause 14, `moved_ends_reborrows`) then ended that loan unreported at the copy (spikes/r7100-loan/lent/routes.py `reg-smut-r-copy-*`). Unchecked: violation borrow-liveness, where the clause's block, on the replaced bytes, is returned.
//~ ERROR R-Loan @18
//~ UNCHECKED violation borrow-liveness
use std::alloc::{bump_alloc};
struct R: forget copy { m: &mut Array[4096] u8, n: Int }
fn main() -> Int {
    let b: Array[4096] u8 = array_repeat(0u8, 4096);
    with al = Bump(R { m: &mut b, n: 0 }, 0usize) {
        let a = arena[al]();
        with a { let r = rc[a.alloc](5); destroy r; };
        0
    }
}
handler Bump(mut r: R, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let m = unsafe {
            let q = self.r;
            mem_from_ptr(bump_alloc(bytes_storage(&mut *self.r.m), &mut self.used, &l), l.size)
        };
        *self.r.m = array_repeat(0u8, 4096);
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
