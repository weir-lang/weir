// corpus.md §5.S.4 A-loan-shared-after-mut-perform-block ✅ value 5: R-loan-shared-ends-mut-perform-block's neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200)
// Differs from R-loan-shared-ends-mut-perform-block in one thing; R-Loan clause 14 holds both ways, and here no shared and mutable borrow of one place are both used.
//~ OUTCOME value 5
effect E { tail op set(x: &mut Int) -> Unit; }
handler H for E { tail set(x: &mut Int) { *x = 5 } }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    with h = H { h.set({ m }) };
    let w = &n;
    *w
}
