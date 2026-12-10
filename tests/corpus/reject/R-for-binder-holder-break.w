// corpus.md §5.U R-for-binder-holder-break ❌ R-Escape: `r = &i; break` leaves outer `r` borrowing a counted `for`'s binder, which ends with the scope the `break` crosses
// Decision 3665 (hole, found by review during the R-Escape simplification attempt, decision 3660). The `break` ended the binder's scope with no block end's check (`close_exit_scopes` judged only scopes registered in `block_ends`), so `r`, which outlives it, was never judged against `i`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let z = 5;
    let r = &z;
    for i in 0..1 {
        r = &i;
        break;
    };
    *r
}
