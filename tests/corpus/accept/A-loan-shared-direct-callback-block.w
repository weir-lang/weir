// corpus.md §5.S.4 A-loan-shared-direct-callback-block ✅ value 5: R-loan-shared-ends-mut-callback-block's neighbour, the place read directly after the write (decision 7200)
// Differs from R-loan-shared-ends-mut-callback-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 5
fn go(g: fn(&mut Int) -> Unit) -> Int {
    let n = 0;
    let m = &mut n;
    g({ m });
    n
}
fn main() -> Int { go(|x: &mut Int| -> Unit { *x = 5 }) }
