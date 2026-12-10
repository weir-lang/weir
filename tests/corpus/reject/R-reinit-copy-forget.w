// corpus.md §5.K.14 R-reinit-copy-forget ❌ R-Loan Assigning a forgotten copy local does not start a new generation

// Rejected since decision 644: `x = 2` writes `x` while `r = &x` is live, ending its loan (R-Loan, *Exclusivity*). Before: a borrow of it stays live and reads the new value. Since decision 276 `forget x` leaves `x` owned, so the assignment is no re-initialisation at all.
//~ ERROR R-Loan @10
fn main() -> Int {
    let x = 1;
    let r = &x;
    forget x;
    x = 2;
    *r
}
//| fn main() -> Int {
//|     let x = 1;
//|     let r = &x;
//|     forget x;
//|     x = 2;
//|     *r
//| }
