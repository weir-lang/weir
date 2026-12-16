// corpus.md §5.Z.1 A-bytes-elem-borrow ✅ R-Bytes, R-Loan: a byte view is an ordinary `&Slice u8` (decision 12554), so the generic `index_mut` lends one of its bytes for a write and `index_ref` lends one for a read, beside the byte operations over the same array
// `a` holds 1, 2, 3, 4; `bump` writes 7 into byte 1 through a borrow of the element, `byte_set` writes 9 into byte 3, and two element borrows of the shared view read bytes 0 and 1 back. Value 1 + 7 * 10 + 9 * 100 = 971.
//~ OUTCOME value 971
use std::slice::{index_ref_checked as slice_ref, index_mut_checked as slice_ref_mut};
fn bump[p: Panic](b: &mut Slice u8, i: usize) -> Unit {
    let e = slice_ref_mut<u8>[p](b, i);
    *e = 7u8
}
fn main[p: Panic]() -> Int {
    let a = [1u8, 2u8, 3u8, 4u8];
    let v = array_view_mut(&mut a);
    bump[p](&mut *v, 1usize);
    byte_set[p](v, 3usize, 9u8);
    let r = array_view(&a);
    let e0 = slice_ref<u8>[p](r, 0usize);
    let e1 = slice_ref<u8>[p](r, 1usize);
    from<u8, Int>(*e0) +% from<u8, Int>(*e1) *% 10 +% from<u8, Int>(byte_at[p](r, 3usize)) *% 100
}
