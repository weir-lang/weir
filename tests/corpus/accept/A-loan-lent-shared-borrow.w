// corpus.md §5.K.148 A-loan-lent-shared-borrow ✅ R-Loan: R-loan-lent-ended-by-value-use's neighbour, a shared borrow of the place `bytes_storage` lends the region, read beside the instance's own loan of it (hole 7291)
// The instance's loan is shared, so a shared borrow of the place ends nothing (R-Loan clause 14 ends exclusive loans only). Value 5 + 6.
//~ OUTCOME value 11
use std::alloc::{bump_alloc};
fn main() -> Int {
    let b: Array[4096] u8 = array_repeat(0u8, 4096);
    with al = Bump(&mut b, 0usize, 0) {
        let a = arena[al]();
        let r = alloc_ref(a, 5);
        let q = alloc_ref(a, 6);
        let s = *r +% *q;
        destroy a;
        s
    }
}
handler Bump(mut buf: &mut Array[4096] u8, mut used: usize, mut seen: Int) for Alloc {
    tail alloc(l: Layout) {
        let m = unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) };
        let w = &*self.buf;
        self.seen = wrap<usize, Int>(bytes_len(array_view(w)));
        m
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
