// corpus.md §5.K.148 R-bytes-storage-referent-passed ❌ R-Loan: R-bytes-storage-referent-replaced with the field's `&mut` value handed to a helper, `put(self.buf, array_repeat(0u8, 4096))`, that assigns through it
// Decision 1280 (found by its first fix's fuzzer run: `WEIR_MUT_ONLY=bytes_storage WEIR_MUT_SEED=20261281` mutant 13463 of R-bytes-storage-referent-replaced, `store-to-helper@holder`, with 51 like it). The field's `&mut` value passed on is an `&mut` operand the callee writes through, which ends the instance's loan of what it borrows (decision 1461). Unchecked: violation borrow-liveness, where the arena places `r`.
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
        put(self.buf, array_repeat(0u8, 4096));
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
fn put(h: &mut Array[4096] u8, x: Array[4096] u8) -> Unit { *h = x }
