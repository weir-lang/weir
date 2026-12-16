// corpus.md §5.Z.1 R-bytes-elem-borrow-written ❌ R-Loan: A-bytes-elem-borrow's neighbour, a byte of an array written through a fresh writing view while a borrow of that byte, lent by `index_ref` of a shared view, is still read after
// The element borrow `e` holds the shared loan of `a` its view took, so `array_view_mut(&mut a)` hands a writer of `a` while `e` is live (R-Loan). Unchecked, `byte_set` stamps `a`, and the read through `e` meets its referent written after it was lent: frozen-referent.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
use std::slice::{index_ref_checked as slice_ref};
fn main[p: Panic]() -> Int {
    let a = [1u8, 2u8, 3u8];
    let e = slice_ref<u8>[p](array_view(&a), 1usize);
    byte_set[p](array_view_mut(&mut a), 1usize, 9u8);
    from<u8, Int>(*e)
}
