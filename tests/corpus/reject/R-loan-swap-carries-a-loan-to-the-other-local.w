// corpus.md §5.K.208 R-loan-swap-carries-a-loan-to-the-other-local ❌ R-Loan: after `swap(&mut r, &mut q)` it is `q` that holds the loan of `a`
// Found by breaking the self-hosted check: with a mutant of `exchanges` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @5
//~ UNCHECKED violation frozen-referent
fn main() -> Int { let a = 1; let b = 2; let r = &a; let q = &b; swap(&mut r, &mut q); a = 5; *q }
