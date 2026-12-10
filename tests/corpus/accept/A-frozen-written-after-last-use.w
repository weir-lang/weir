// corpus.md §5.S.2 A-frozen-written-after-last-use ✅ value 6: `x` written after the last use of `w = &x` and read through a borrow taken after the write; the frozen-referent monitor sees uses only, and each borrow its own stamp (decision 6500)
// The write ends `w`'s loan (R-Loan clause 15), which nothing uses after it. `v` is taken after the write, so its stamp is the write's. The neighbour of R-loan-result-behind-mut.
//~ OUTCOME value 6
fn main() -> Int {
    let x = 1;
    let w = &x;
    let y = *w;
    x = 5;
    let v = &x;
    y +% *v
}
