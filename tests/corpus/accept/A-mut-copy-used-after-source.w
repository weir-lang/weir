// corpus.md §5.S.7 A-mut-copy-used-after-source ✅ value 3: `let b = a` copies an `&mut` that is not used again: writes and reads through the copy are the reborrow's own (decision 7940)
// A copy of an `&mut` is the reborrow `&mut *a` (R-Loan clause 14), live while `b` is used; nothing through `a` ends it.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 1;
    let a = &mut n;
    let b = a;
    *b = 2;
    *b = *b +% 1;
    *b
}
