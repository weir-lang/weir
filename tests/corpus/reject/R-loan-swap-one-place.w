// corpus.md §5.K.207 R-loan-swap-one-place ❌ R-Loan: `swap(q, q)` hands on one place as two
// Both operands of `swap` are written, so they are two places (R-Loan clause 25, decision 16625).
//~ ERROR R-Loan @4
fn f(q: &mut Int) -> Unit { swap(q, q) }
fn main() -> Int {
    let x = 1;
    f(&mut x);
    x
}
