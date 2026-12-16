// corpus.md §5.S.4 A-loan-reborrow-read-before-byte-set-block ✅ value 0: R-loan-use-ends-reborrow-byte-set-block's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-byte-set-block in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
fn main[p: Panic]() -> u8 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &*m;
    let t = byte_at[p](array_view(w), 0usize);
    byte_set[p](array_view_mut({ m }), 0usize, 7u8);
    t
}
