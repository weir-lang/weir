// corpus.md §5.U R-for-binder-return-borrow ❌ R-Escape: `return &i` leaves a counted `for` whose binder `i` ends with the binder's scope, which the exit crosses
// Decision 3665 (hole, found by review during the R-Escape simplification attempt, decision 3660). The binder's scope, which the `for` pushes around the body block, had no block end: an exit ended it without judging its value or holders against `i`, and `i` is a copy local `dead` never calls gone, so no later use reported it.
//~ ERROR R-Escape @6
//~ UNCHECKED violation borrow-liveness
fn f(z: &Int) -> &Int {
    for i in 0..1 { return &i; };
    z
}
fn main() -> Int {
    let z = 5;
    let r = f(&z);
    *r
}
