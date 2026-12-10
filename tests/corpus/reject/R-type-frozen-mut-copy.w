// corpus.md §5.S.2 R-type-frozen-mut-copy ❌ W-Type, R-Loan: `let a = *r` with `r: &&mut Int`: copying an `&mut` out of `&` storage would write what the `&` freezes

// Before decision 644 an `&mut` read out of shared storage was a copy that could write (decision 124), so a read through `r` observed the later store. Reborrowing `&**r` is the fix. Since decision 7194 the write `*a = 5` goes through `m`'s exclusive loan only, never `r`'s shared one, which freezes `m` and so ends, and `**r` reads an ended loan (R-Loan clause 15).
//~ ERROR W-Type @6
//~ ERROR R-Loan @6
fn main() -> Int { let x = 1; let m = &mut x; let r = &m; let a = *r; *a = 5; **r }
