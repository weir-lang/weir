// corpus.md §5.S.4 A-loan-shared-reborrow-call-if ✅ value 0: R-loan-shared-ends-mut-call-if's neighbour, the shared borrow a reborrow through the `&mut`, read before the write (decision 7200)
// Differs from R-loan-shared-ends-mut-call-if in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 0
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    let c = true;
    set(if c { m } else { m });
    t
}
