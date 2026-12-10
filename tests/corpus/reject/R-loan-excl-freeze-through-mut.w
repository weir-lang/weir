// corpus.md §5.S.2 R-loan-excl-freeze-through-mut ❌ R-Loan `let r = &m; *m = 5; **r`: a write through the `&mut` a live `&` reaches ends its loan (the freeze)

// `r = &m` freezes what `m` reaches, `x` included: `*m = 5` goes through `m`'s exclusive loan, which `r`'s shared loan holds, so it ends that loan and the read `**r` is R-Loan (decision 644). Accepted before; the run reads 5.
//~ ERROR R-Loan @5
fn main() -> Int { let x = 1; let m = &mut x; let r = &m; *m = 5; **r }
