// corpus.md §5.S.2 R-loan-param-mut-reborrow-write ❌ R-Loan: `fn f(x: &mut Int)` borrows `y = &x`, writes `*x` and reads `**y` (hole 6724)
// `y` lends the parameter `x`, whose storage holds the caller's `&mut`, which points to the referent `*x` the write lands on: the write ends `y`'s loan (R-Loan clause 15), and `**y` is R-Loan. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @5
//~ UNCHECKED violation frozen-referent
fn f(x: &mut Int) -> Int { let y = &x; *x = 5; **y }
fn main() -> Int { let n = 0; f(&mut n) }
