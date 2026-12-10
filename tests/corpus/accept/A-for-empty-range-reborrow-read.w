// corpus.md §5.K.149 A-for-empty-range-reborrow-read ✅ R-Escape, R-Loan: R-for-empty-range-reborrow-destroyed's neighbour: after the loop `r` borrows `x` or `y`, and both are only read
// The loop runs no iteration for `n = 0`, so `*r` reads `x` (decision 1480). Value 1 + 1 = 2.
//~ OUTCOME value 2
fn f(n: Int) -> Int {
    let x = 1;
    let y = 2;
    let r = &x;
    for k in 0..n { r = &y; };
    *r +% x
}
fn main() -> Int { f(0) }
