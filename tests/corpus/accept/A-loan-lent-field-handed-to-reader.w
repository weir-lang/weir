// corpus.md §5.K.148 A-loan-lent-field-handed-to-reader ✅ R-Loan: R-loan-lent-ended-by-value-use's neighbour, the field's `&mut` handed by value to a callee that only reads through it: a call operand is its callee's footprint's, not a use ending the loan the instance holds for its life (R-Loan clause 14; hole 7291)
// `blen` writes nothing through `b` (R-Footprint), so the call ends no loan of `*self.buf`; base, master and the fix accept it. Two allocations, one chunk: value 5 + 6.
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
        let n = blen(self.buf);
        self.seen = wrap<usize, Int>(n);
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
fn blen(b: &mut Array[4096] u8) -> usize { bytes_len(array_view(&*b)) }
