// corpus.md §5.S.4 A-loan-shared-after-mut-dyn-block ✅ value 5: R-loan-shared-ends-mut-dyn-block's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-dyn-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 5
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let m = &mut n;
    let d = dyn[al] |x: &mut Int| -> Unit { *x = 5 };
    d({ m });
    let w = &n;
    destroy[fr] d;
    *w
}
