// corpus.md §5.Z.2 R-bytes-copy-view-then-write ❌ R-Loan: a live view lends the buffer, so assigning a copy of another buffer over it ends the view's loan while the view is still read, as R-array-view-then-write (decision 4865)
// `s` views `b`; `b = c` writes all of `b` with a copy of `c` (`c` stays usable); `s` is read after. Unchecked, the assigned-over bytes ended at the write and the view finds them gone.
//~ ERROR R-Loan @10
//~ UNCHECKED violation borrow-liveness
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice[p](array_view(&b), 0, 2);
    b = c;
    from<u8, Int>(byte_at[p](s, 0)) +% from<u8, Int>(byte_at(array_view(&c), 0usize))
}
