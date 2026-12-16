// corpus.md §5.S.2 R-loan-handle-bytes-view-call ❌ R-Loan: an `&mut Slice u8` view of a byte array handed to a call beside a borrow of one of its bytes (hole 6581, found by its hunt)
// `m = array_view_mut(&mut n)` writes `n`'s bytes: its pointee `Slice u8` may point into an `Array[4] u8` (`may_same`, decision 6721), so `go` is handed a writer of `n` together with `array_ref(&n, 0usize)`, which reaches it (*Handing*, at the call's line; `m` on a line of its own as in R-loan-handle-view-call, decision 10131). R-loan-handle-view-call's byte form, which `store_le` writes as one word (decisions 6722, 12554). Unchecked, `go` stores through the view and reads byte 0 through `w`.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn go[pa: Panic](w: &u8, m: &mut Slice u8) -> u8 { store_le<u32>[pa](m, 0usize, 7u32); *w }
fn main[pa: Panic]() -> u8 {
    let n = [0u8, 0u8, 0u8, 0u8];
    let m = array_view_mut(&mut n);
    go[pa](array_ref(&n, 0usize),
        m)
}
