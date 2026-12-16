// corpus.md §5.K.148 A-loan-lent-holder-field-read ✅ R-Loan: R-loan-lent-ended-by-holder-copy's neighbour, the `Int` field beside the `&mut` read out of the by-value holder instead of the holder copied (hole 7291)
// A value holding no `&mut` ends no reborrow (R-Loan clause 14), so the instance's loan of `*self.r.m` lives on. Value 5 + 6.
//~ OUTCOME value 11
use std::alloc::{bump_alloc};
struct R: forget copy { m: &mut Array[4096] u8, n: Int }
fn main() -> Int {
    let b: Array[4096] u8 = array_repeat(0u8, 4096);
    with al = Bump(R { m: &mut b, n: 7 }, 0usize, 0) {
        let a = arena[al]();
        let r = alloc_ref(a, 5);
        let q = alloc_ref(a, 6);
        let s = *r +% *q;
        destroy a;
        s
    }
}
handler Bump(mut r: R, mut used: usize, mut seen: Int) for Alloc {
    tail alloc(l: Layout) {
        let k = self.r.n;
        self.seen = self.seen +% k;
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.r.m), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
