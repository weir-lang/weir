// corpus.md §5.S.2 R-loan-excl-bytes-write-under-slice-mut ❌ R-Loan `let s = slice_mut(&mut b, …); b = …; put_str(s, …)`: the write to `b` ends the exclusive loan `s` holds (mutation-fuzzer hole, mutant 35899)

// Accepted before decision 644, where the run tripped `violation[borrow-liveness]`: `b = array_repeat(0u8, 4)` drops the byte array the live `&mut` slice `s` reaches. Under exclusivity the write ends `s`'s loan, so the use of `s` is R-Loan.
//~ ERROR R-Loan @10
//~ UNCHECKED violation borrow-liveness
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice_mut[p](array_view_mut(&mut b), 1, 4);
    b = array_repeat(0u8, 4);
    put_str[p](s, 18446744073709551615usize, "x");
    1
}
