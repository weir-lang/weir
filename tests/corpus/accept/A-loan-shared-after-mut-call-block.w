// corpus.md §5.S.4 A-loan-shared-after-mut-call-block ✅ value 5: R-loan-shared-ends-mut-call-block's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-call-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 5
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    set({ m });
    let w = &n;
    *w
}
